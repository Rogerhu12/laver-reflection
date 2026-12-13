import LTF.H.Rows
import LTF.H.Length
import LTF.H.Recognize
import LTF.A.DefTerm

/-! # Propagating syntax along a successful tape

Fix the assignment and a pair of test sets from the implementation. A row
for a suffix must certify a genuine drop. For the two substitution rows,
test the *input* at the arity given by the assignment length plus the local
depth. No property of the resulting numeral is needed for formation. -/
namespace LTF.H
open LTF.A.Model hiding Closed

variable {M : Type} [Ops M] [IsPA M]

def GoodDrop (r : M) : Prop :=
  ∀ a j b, r = pack 0 [a,j,b] → Drops a j b

def GoodSyntax (k : Nat) (a m B s r : M) : Prop :=
  ∀ h x y, r = pack k [a,h,x,y] → lt (add x (add m h)) B → mark s x (add m h)

def Good (a m B s u r : M) : Prop :=
  GoodDrop r ∧ GoodSyntax 2 a m B s r ∧ GoodSyntax 3 a m B u r

private theorem goodDrop_def : Definable (GoodDrop (M := M)) := by
  unfold Definable GoodDrop pack
  simp only [List.foldr]
  repeat' first
    | apply dp_all | apply dp_imp | apply dp_eq | apply dp_drops
    | apply dt_var | apply dt_const | apply dt_pair

omit [IsPA M] in
private theorem goodSyntax_def (k : Nat) (a m B s : M) :
    Definable (GoodSyntax k a m B s) := by
  unfold Definable GoodSyntax pack
  simp only [List.foldr]
  repeat' first
    | apply dp_all | apply dp_imp | apply dp_eq | apply dp_lt | apply dp_mark
    | apply dt_var | apply dt_const | apply dt_pair | apply dt_add

theorem good_def (a m B s u : M) : Definable (Good a m B s u) :=
  dp_and goodDrop_def (dp_and (goodSyntax_def 2 a m B s) (goodSyntax_def 3 a m B u))

variable {a m B s u h x y : M} {R : Prior M}

private theorem term_ok (len : Drops a m (num 0)) (cl : Closed B s u)
    (ih : ∀ k xs, R k xs → Good a m B s u (pack k xs))
    (st : TermRow R a h x y) (b : lt (add x (add m h)) B) : mark s x (add m h) := by
  rcases st with ⟨i,rfl,v⟩ | ⟨rfl,_⟩ | ⟨t,z,rfl,_,ht⟩ |
    ⟨t,p,z,w,ht,hp,k,hk,rfl,_⟩
  · apply cl.var b
    rcases v with ⟨hi,_⟩ | ⟨j,z,rfl,⟨suffix,ref⟩,_⟩
    · exact lt_of_lt_of_le hi (le_add_left _ _)
    · have d := (ih _ _ ref).1 a j (pair z suffix) rfl
      rw [add_comm m h]
      exact add_lt_add_left (index_lt len d) h
  · exact cl.zero b
  · exact cl.succ b ((ih _ _ ht).2.1 h t z rfl (smallL b))
  · exact cl.op hk b ((ih _ _ ht).2.1 h t z rfl (smallL b))
      ((ih _ _ hp).2.1 h p w rfl (smallR b))

private theorem bd_ok (cl : Closed B s u)
    (ih : ∀ k xs, R k xs → Good a m B s u (pack k xs))
    (st : BdStep R a h x y) (b : lt (add x (add m h)) B) : mark u x (add m h) := by
  rcases st with ⟨rfl,_⟩ | ⟨t,p,z,w,st⟩
  · exact cl.bot b
  rcases st with ⟨⟨k,hk,rfl,_⟩,ht,hp⟩ | ⟨⟨k,hk,rfl,_⟩,ht,hp⟩ | ⟨⟨k,hk,rfl,_⟩,ht,hp⟩
  · exact cl.atom hk b ((ih _ _ ht).2.1 h t z rfl (smallL b))
      ((ih _ _ hp).2.1 h p w rfl (smallR b))
  · exact cl.logic hk b ((ih _ _ ht).2.2 h t z rfl (smallL b))
      ((ih _ _ hp).2.2 h p w rfl (smallR b))
  · apply cl.binder hk b ((ih _ _ ht).2.1 h t z rfl (smallL b))
    have body := (ih _ _ hp).2.2 (S h) p w rfl
    rw [add_succ] at body
    exact body (smallBinder b)

theorem good_step (len : Drops a m (num 0)) (cl : Closed B s u)
    (R : Prior M) (r : M) (st : Step R r)
    (ih : ∀ k xs, R k xs → Good a m B s u (pack k xs)) : Good a m B s u r := by
  refine ⟨?_, ?_, ?_⟩
  · rintro t j v rfl
    rcases st.drop with ⟨rfl,rfl⟩ | ⟨z,w,i,rfl,rfl,ref⟩
    · exact drops_start _
    · exact drops_next z ((ih _ _ ref).1 w i v rfl)
  · rintro h t v rfl
    exact term_ok len cl ih st.term
  · rintro h p q rfl
    exact bd_ok cl ih st.bd

theorem Checked.formed {base c l k p q : M} (tape : Checked base c l)
    (root : Seen base c l 3 [a,k,p,q]) (len : Drops a m (num 0)) :
    Formed (pair k p) m := by
  apply formed_of
  intro D t v cl b
  have g := tape.induct (good_def a m D t v) (good_step len cl) root
  exact g.2.2 k p q rfl b

end LTF.H
