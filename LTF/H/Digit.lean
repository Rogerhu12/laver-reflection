import LTF.A.Comprehension

/-! A tape digit is fixed by its address even when all four codes are nonstandard. -/

namespace LTF.H
open LTF.A.Model

variable {M : Type} [Ops M]

def Digit (B c i x : M) : Prop :=
  lt x B ∧ ∃ q, lt q (S c) ∧ ∃ r, lt r (pow B i) ∧
    c = add r (mul (pow B i) (add x (mul B q)))

theorem digit_def (B c : M) : Definable₂ (Digit B c) := by
  unfold Definable₂ Digit S
  definable

/-- The quotient at place i determines the quotient at place i+1.
Once both are fixed, cancelling the high part recovers the digit. -/
theorem digit_unique [IsPA M] {B c i x y : M} (h : Digit B c i x) (g : Digit B c i y) :
    x = y := by
  obtain ⟨hx,q,_,r,hr,hc⟩ := h
  obtain ⟨hy,t,_,s,hs,gc⟩ := g
  rw [add_comm r] at hc
  rw [add_comm s] at gc
  have e := Comprehension.quotient_unique hr hs (hc.symm.trans gc)
  rw [add_comm x, add_comm y] at e
  have eq := Comprehension.quotient_unique hx hy e
  rw [eq] at e
  exact add_left_cancel e

end LTF.H
