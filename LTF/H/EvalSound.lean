import LTF.H.EvalRows
import LTF.H.Length
import LTF.A.Coherent
import LTF.A.Table

/-! # Comparing evaluation rows with a bounded truth table

Agreement is required precisely at the available entries. In particular,
the extra endpoint tested by the table need never be read from the tape.
The bit for each actual child is checked against the same table. -/

namespace LTF.H
open LTF.A.Model

variable {M : Type} [Ops M]

private def Matches (D s u : M) (R : Prior M) :=
  (∀ a i z, R 0 [a,i,z] → Drops a i z) ∧
  (∀ a t v, R 1 [a,t,v] → ∀ w, TB D t a w → v = w) ∧
  (∀ a p v, R 2 [a,p,v] → lt a D → lt p D → mark s p a → BitResult v (mark u p a))

private def MatchRow (D s u r : M) := Matches D s u (fun k xs => r = pack k xs)

variable [IsPA M] {D s u a p v w q l : M} {R : Prior M}

private theorem match_def (D s u : M) : Definable (MatchRow D s u) := by
  unfold Definable MatchRow Matches BitResult pack
  simp only [List.foldr]
  repeat' first
    | apply dp_drops | apply dp_tb | apply dp_mark
    | apply dp_and | apply dp_all | apply dp_imp | apply dp_eq
    | apply dp_lt | apply dp_or | apply dp_iff
    | apply dt_var | apply dt_const | apply dt_pair

private theorem Matches.term (ih : Matches D s u R) (st : EvalTerm R a p v)
    (ht : TB D p a w) : v = w := by
  obtain ⟨x',_,y',_,m',_,n',_,h⟩ := tb_last ht
  rcases st with ⟨i,rfl,b,rd⟩ | ⟨rfl,rfl⟩ | ⟨x,m,rfl,rx,rfl⟩ |
      ⟨x,y,m,n,rx,ry,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
    simp [TStep,node_eq] at h
  · obtain ⟨rfl,g⟩ := h
    have d := ih.1 _ _ _ rd
    exact gets_unique ⟨b,lt_of_lt_of_le (snd_lt_pair v b) (lt_succ.mp d.2.1),d⟩ g
  · exact h.symm
  · obtain ⟨h',rfl,rfl⟩ := h
    exact congrArg S (ih.2.1 _ _ _ rx _ h')
  · obtain ⟨hx,hy,⟨rfl,rfl⟩,rfl⟩ := h
    rw [ih.2.1 _ _ _ rx _ hx, ih.2.1 _ _ _ ry _ hy]
  · obtain ⟨hx,hy,⟨rfl,rfl⟩,rfl⟩ := h
    rw [ih.2.1 _ _ _ rx _ hx, ih.2.1 _ _ _ ry _ hy]
  · obtain ⟨hx,hy,⟨rfl,rfl⟩,rfl⟩ := h
    rw [ih.2.1 _ _ _ rx _ hx, ih.2.1 _ _ _ ry _ hy]

private theorem Matches.children (ih : Matches D s u R)
    (hq : lt q D) (ready : Ready D s a q l)
    (refs : ∀ i, lt i l → R 2 [pair i a,q,num 1] ∨ R 2 [pair i a,q,num 0]) :
    ∀ i, lt i l → (R 2 [pair i a,q,num 1] ↔ mark u q (pair i a)) := by
  intro i hi
  obtain ⟨ha,hs⟩ := ready i (lt_succ.mpr (.inl hi))
  refine ⟨fun h => (ih.2.2 _ _ _ h ha hq hs).2.mp rfl, ?_⟩
  intro pos
  rcases refs i hi with h|h
  · exact h
  · have e := (ih.2.2 _ _ _ h ha hq hs).2.mpr pos
    exact False.elim ((by decide : (0 : Nat) ≠ 1) (num_inj.mp e))

private theorem Matches.bd (ih : Matches D s u R) (acc : Accurate D D s u)
    (st : EvalBd R a p v) (ha : lt a D) (hp : lt p D) (hs : mark s p a) :
    BitResult v (mark u p a) := by
  have ready := (acc _ _ hp hp ha).1.mp hs
  rcases st with ⟨rfl,rfl⟩ | ⟨x,y,m,n,h⟩ | ⟨t,b,k,rt,refs,h⟩
  · rw [((acc.closed a ha).1 hp).2]
    exact ⟨.inl rfl, ⟨fun e => (by decide : (0 : Nat) ≠ 1) (num_inj.mp e), False.elim⟩⟩
  · rcases h with ⟨rx,ry,⟨rfl,val⟩ | ⟨rfl,val⟩⟩ | ⟨rx,ry,⟨rfl,val⟩ | ⟨rfl,val⟩⟩
    · obtain ⟨i,j,hi,hj,_⟩ := entry_eq.mp ready
      rw [ih.2.1 _ _ _ rx _ hi, ih.2.1 _ _ _ ry _ hj] at val
      rw [((acc.atomic ha i j hi hj).1 hp).2]
      exact val
    · obtain ⟨i,j,hi,hj,_⟩ := entry_lt.mp ready
      rw [ih.2.1 _ _ _ rx _ hi, ih.2.1 _ _ _ ry _ hj] at val
      rw [((acc.atomic ha i j hi hj).2 hp).2]
      exact val
    · obtain ⟨hx,hy,_⟩ := entry_imp.mp ready
      rw [(ih.2.2 _ _ _ rx ha (lt_trans (node_left ..) hp) hx).2,
          (ih.2.2 _ _ _ ry ha (lt_trans (node_right ..) hp) hy).2] at val
      rw [((acc.binary ha hx hy).1 hp).2]
      exact val
    · obtain ⟨hx,hy,_⟩ := entry_conj.mp ready
      rw [(ih.2.2 _ _ _ rx ha (lt_trans (node_left ..) hp) hx).2,
          (ih.2.2 _ _ _ ry ha (lt_trans (node_right ..) hp) hy).2] at val
      rw [((acc.binary ha hx hy).2 hp).2]
      exact val
  · rcases h with ⟨rfl,val⟩ | ⟨rfl,val⟩
    · obtain ⟨i,hi,body,_⟩ := entry_all.mp ready
      obtain rfl := ih.2.1 _ _ _ rt _ hi
      have e := ih.children (lt_trans (node_right ..) hp) body refs
      rw [((acc.binder ha _ hi body).1 hp).2]
      exact ⟨val.1, val.2.trans ⟨fun g j hj => (e j hj).mp (g j hj),
        fun g j hj => (e j hj).mpr (g j hj)⟩⟩
    · obtain ⟨i,hi,body,_⟩ := entry_ex.mp ready
      obtain rfl := ih.2.1 _ _ _ rt _ hi
      have e := ih.children (lt_trans (node_right ..) hp) body refs
      rw [((acc.binder ha _ hi body).2 hp).2]
      exact ⟨val.1, val.2.trans ⟨fun ⟨j,hj,g⟩ => ⟨j,hj,(e j hj).mp g⟩,
        fun ⟨j,hj,g⟩ => ⟨j,hj,(e j hj).mpr g⟩⟩⟩

private theorem match_step (acc : Accurate D D s u)
    (R : Prior M) (r : M) (st : EvalStep R r)
    (ih : ∀ k xs, R k xs → MatchRow D s u (pack k xs)) : MatchRow D s u r := by
  have prev : Matches D s u R :=
    ⟨fun a i z h => (ih _ _ h).1 a i z rfl,
     fun a t v h => (ih _ _ h).2.1 a t v rfl,
     fun a p v h => (ih _ _ h).2.2 a p v rfl⟩
  refine ⟨?_,?_,?_⟩
  · rintro b j t rfl
    rcases st.drop with ⟨rfl,rfl⟩ | ⟨x,z,i,rfl,rfl,h⟩
    · exact drops_start _
    · exact drops_next x (prev.1 _ _ _ h)
  · rintro b t m rfl w ht
    exact prev.term st.term ht
  · rintro b q v rfl
    exact prev.bd acc st.bd

variable {B c n k z : M}

theorem Run.drop (run : Run B c n) (h : Seen B c n 0 [a,k,z]) : Drops a k z := by
  obtain ⟨s,u,_,_,acc⟩ := has_table B
  exact (run.induct (match_def B s u) (match_step acc) h).1 a k z rfl

theorem Run.correct (run : Run B c n) (acc : Accurate D D s u) (ha : lt a D)
    (hp : lt p D) (hs : mark s p a) (h : Seen B c n 2 [a,p,v]) :
    BitResult v (mark u p a) :=
  (run.induct (match_def D s u) (match_step acc) h).2.2 a p v rfl ha hp hs

end LTF.H
