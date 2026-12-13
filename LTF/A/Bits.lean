import Std

namespace LTF.A

/-- An arithmetic bounded formula for membership in a finite set of bit positions.
The bit at position zero is the least significant bit. -/
def HasBit (s i : Nat) : Prop :=
  ∃ q, q < s+1 ∧ ∃ r, r < 2^i ∧ s = 2^i * (2*q+1) + r

theorem hasBit_iff_testBit (s i : Nat) : HasBit s i ↔ s.testBit i = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨q, _, r, hr, rfl⟩
    rw [Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hr]
    omega
  · intro h
    have hq := Nat.div_le_self s (2^i)
    refine ⟨s / 2^i / 2, by omega, s % 2^i, Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
    rw [show 2*(s / 2^i / 2) + 1 = s / 2^i by omega]
    exact (Nat.div_add_mod s (2^i)).symm

theorem no_large_bits {s i : Nat} (h : s < 2^i) : ¬ HasBit s i := by
  rw [hasBit_iff_testBit, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  decide

/-- External finite comprehension, with an explicit bound on the code. -/
theorem bit_comprehension (P : Nat → Prop) (n : Nat) :
    ∃ s, s < 2^n ∧ ∀ i, i < n → (HasBit s i ↔ P i) := by
  induction n generalizing P with
  | zero => exact ⟨0, by decide, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨s, hs, he⟩ := ih (fun i => P i.succ)
    have first : ∃ b : Nat, b < 2 ∧ (b = 1 ↔ P 0) := by
      by_cases h : P 0
      · exact ⟨1, by decide, by simp [h]⟩
      · exact ⟨0, by decide, by simp [h]⟩
    obtain ⟨b, hb, hp⟩ := first
    refine ⟨2*s+b, by rw [Nat.pow_succ]; omega, ?_⟩
    intro i hi
    rw [hasBit_iff_testBit]
    cases i with
    | zero =>
      rw [Nat.testBit_zero, decide_eq_true_eq, show (2*s+b) % 2 = b by omega]
      exact hp
    | succ i =>
      rw [Nat.testBit_succ, show (2*s+b) / 2 = s by omega, ← hasBit_iff_testBit]
      exact he i (Nat.lt_of_succ_lt_succ hi)

end LTF.A
