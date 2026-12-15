import LTF.GROWTH.Witness.ArInput
import LTF.GROWTH.Input

/-! The unrestricted rows may occur anywhere in the input trace.
A substitution certificate singles out the bounded subtrees, even
for a formula of nonstandard depth. -/
namespace LTF.B.FromTape.Translate.ArithmeticSlots
open LTF.H (Seen Digit Prior)
open LTF.A.Model hiding slot
open LaverReflection (N slot tag)
open LTF.A.Model.Sequence (E V e_tape e_or e_some e_and Stable stable_tag stable_slot st_more st_nil)
variable {M : Type} [Ops M] [IsPA M] {B c l a p q r f g d : M}
variable {s u v : M} {k : Nat}

def Admitted (s d f : M) := ∃ x, Inst.Has s (num 2) x d f

theorem Admitted.tag (ok : Inst.Valid a s) (h : Admitted s d (A.Model.node k u v)) :
    k ≤ 12 ∧
    ((k = 8 ∨ k = 9) → Admitted s d u ∧ Admitted s d v) ∧
    ((k = 11 ∨ k = 12) → Admitted s (S d) v) := by
  obtain ⟨x,h⟩ := h
  have g := ok _ _ _ _ h
  simp [Inst.Step,num_inj] at g
  rcases g with ⟨rfl,e⟩|⟨i,j,l,m,_,e,_,_⟩|⟨i,j,l,m,_,e,_,_⟩|
    ⟨i,j,l,m,_,e,c,b⟩|⟨i,j,l,m,_,e,c,b⟩|
    ⟨i,j,l,m,_,e,_,b⟩|⟨i,j,l,m,_,e,_,b⟩
  all_goals obtain ⟨rfl,rfl,rfl⟩ := A.Model.node_inj e
  · simp
  · simp
  · simp
  · rw [add_zero] at b
    exact ⟨by decide,fun _ => ⟨⟨_,c⟩,_,b⟩,fun z => False.elim ((by decide : ¬ (8 = 11 ∨ 8 = 12)) z)⟩
  · rw [add_zero] at b
    exact ⟨by decide,fun _ => ⟨⟨_,c⟩,_,b⟩,fun z => False.elim ((by decide : ¬ (9 = 11 ∨ 9 = 12)) z)⟩
  · exact ⟨by decide,fun z => False.elim ((by decide : ¬ (11 = 8 ∨ 11 = 9)) z),fun _ => ⟨_,b⟩⟩
  · exact ⟨by decide,fun z => False.elim ((by decide : ¬ (12 = 8 ∨ 12 = 9)) z),fun _ => ⟨_,b⟩⟩

private theorem pair_eq {x y z w : M} : pair x y = pair z w ↔ x = z ∧ y = w :=
  ⟨pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem Rule.term {R : Prior M} (e : Rule R (H.pack 0 [d,a,u,f])) : ValRow R d a u f := by
  simp [Rule,H.pack,pair_eq,num_inj] at e
  obtain ⟨_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,_,st⟩ := e
  exact st

theorem Rule.formula {R : Prior M} (e : Rule R (H.pack 1 [d,a,f])) :
    MatRow R d a f ∨ Binder R d a f := by
  simp [Rule,H.pack,pair_eq,num_inj] at e
  rcases e with ⟨_,_,_,⟨rfl,rfl,rfl⟩,st⟩|⟨_,_,_,⟨rfl,rfl,rfl⟩,st⟩
  · exact .inl st
  · exact .inr st

theorem Rule.matrix {R : Prior M} (e : Rule R (H.pack 1 [d,p,f]))
    (ok : Inst.Valid a s) (h : Admitted s d p) : MatRow R d p f := by
  rcases e.formula with g|⟨u,g,_,⟨rfl,_⟩|⟨rfl,_⟩⟩
  · exact g
  · exact False.elim ((by decide : ¬ 13 ≤ 12) (h.tag ok).1)
  · exact False.elim ((by decide : ¬ 14 ≤ 12) (h.tag ok).1)

theorem Tape.induct (tape : Tape B c l)
    {P : M → Prop} (dp : Definable P)
    (step : ∀ (R : Prior M) (r : M), Rule R r →
      (∀ k xs, R k xs → P (H.pack k xs)) → P r)
    {k : Nat} {xs : List M} (seen : Seen B c l k xs) : P (H.pack k xs) := by
  let Q := fun i => lt i l → ∀ r, Digit B c i r → P r
  have dQ : Definable Q := by
    have hd := H.digit_def B c
    unfold Q
    definable
  obtain ⟨i,hi,dr⟩ := seen
  suffices g : Q i from g hi _ dr
  apply strong_induction_on i dQ
  intro j ih hj r hr
  obtain ⟨w,hw,h⟩ := tape j hj
  rw [H.digit_unique hr hw]
  apply step _ _ h
  rintro m ys ⟨n,hn,hread⟩
  exact ih n hn (lt_trans hn hj) _ hread

#print axioms Rule.matrix
#print axioms Tape.induct
end LTF.B.FromTape.Translate.ArithmeticSlots
