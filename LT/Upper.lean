import LT.Descent

/-!
§3, algebraic upper bound. The constructor of the trace algebra, including
its descent and critical-point identities in ZF, is deliberately kept separate.
-/

namespace Laver.Descending

universe u w
variable {X : Type u} (A : Descending X)

theorem left_table {g : X} {s : Nat} (t : A.Return g (2^s)) :
    ∀ i, i < 2^s → ∀ j, A.mul (A.left g i) (A.left g j) = A.left g (table s i j) := by
  refine down (Nat.two_pow_pos s) (P := fun i => ∀ j,
    A.mul (A.left g i) (A.left g j) = A.left g (table s i j)) ?_ ?_
  · intro j
    rw [left, A.unit, table_zero, A.left_mod t.hit]
  intro i _ hi ih j
  induction j with
  | zero => rw [left, A.absorb, table_col_zero]; rfl
  | succ j hj =>
    rw [A.left_succ g j, A.distrib, hj, ← A.left_succ g i,
        ih _ (table_lt _ _ _) (table_rise hi j), table_step s i j]

theorem right_lift {g : X} {s : Nat} (t : A.Return g (2^s)) (k : Nat) :
    A.right g k = A.left g (R s 1 k) := by
  induction k with
  | zero => rw [right, R, A.left_mod t.hit, A.left_one]
  | succ k ih =>
    rw [right, ih, R]
    have h := A.left_table t _ (Nat.mod_lt 1 (Nat.two_pow_pos _)) (R s 1 k)
    rw [A.left_mod t.hit, A.left_one, table_mod_left] at h
    exact h

/-- A surviving right power provides an actual classical table witness. -/
theorem upper {g : X} {k : Nat} (h : A.right g k ≠ A.e) :
    ∃ s, 1 ≤ s ∧ 2^k ≤ period s := by
  obtain ⟨s,t⟩ := A.return_power g
  refine ⟨s, R_period (s:=s) (k:=k) ?_⟩
  intro hz
  apply h
  rw [A.right_lift t k, hz, left]

/-- A version of the last paragraph of the proof of (24). All critical-point
information needed from the truncated trace construction is visible here. -/
theorem upper_of_critical {C : Type w} (crit : X → C) (move : C → C) (g : X)
    (k : Nat) (u : Nat → C)
    (start : crit g = u 0)
    (live : ∀ i, i ≤ k → u i ≠ crit A.e)
    (next : ∀ i, i < k → move (u i) = u (i+1))
    (transfer : ∀ x, crit x ≠ crit A.e → crit (A.mul g x) = move (crit x)) :
    ∃ s, 1 ≤ s ∧ 2^k ≤ period s := by
  have seq (i : Nat) (hi : i ≤ k) : crit (A.right g i) = u i := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have h := ih (by omega)
      rw [right, transfer _ (by rw [h]; exact live i (by omega)), h, next i hi]
  apply A.upper (g:=g) (k:=k)
  intro he
  apply live k (Nat.le_refl _)
  rw [← seq k (Nat.le_refl _), he]

end Laver.Descending
