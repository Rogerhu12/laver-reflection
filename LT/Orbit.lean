import LT.Action

/-!
§2.3, (6), and the numerical conclusion (10) of §3.3. The zero-test for a
right power descends directly by projection. This avoids classification of
the image of a row and avoids defining a total inverse threshold in advance.
-/

namespace Laver

def LT : Prop := ∀ k, ∃ s, 1 ≤ s ∧ 2^k ≤ period s

def gamma (s a : Nat) : Nat → Nat
  | 0 => v s a
  | n+1 => act s a (gamma s a n)

def CL : Prop := ∀ n, ∃ s a, 1 ≤ s ∧ 0 < a ∧ a < 2^s ∧ gamma s a n < s

def R (s a : Nat) : Nat → Nat
  | 0 => a % 2^s
  | k+1 => table s a (R s a k)

theorem R_lt (s a k : Nat) : R s a k < 2^s := by
  cases k with
  | zero => exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | succ => exact table_lt _ _ _

theorem R_project {r s : Nat} (h : r ≤ s) (a k : Nat) : R s a k % 2^r = R r a k := by
  induction k with
  | zero => exact Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow _ h)
  | succ k ih =>
    rw [R, R, project h, ← ih, table_mod_right]

theorem R_image (s x a k : Nat) : R s (table s x a) k = table s x (R s a k) := by
  induction k with
  | zero => rw [R, R, table_mod_right, Nat.mod_eq_of_lt (table_lt _ _ _)]
  | succ k ih => rw [R, R, ih, ld s x a]

theorem gamma_R (s a n : Nat) : gamma s a n = v s (R s a n) := by
  induction n with
  | zero => rw [gamma, R, v_mod]
  | succ n ih => rw [gamma, R, act_spec, ih]

theorem gamma_iff_R (s a n : Nat) : gamma s a n < s ↔ R s a n ≠ 0 := by
  rw [gamma_R, v_ne (R_lt _ _ _)]

def f (s : Nat) : Nat := (period s).log2

theorem f_spec (s : Nat) : f s ≤ s ∧ period s = 2^(f s) := by
  obtain ⟨r, hr, he⟩ := rowPeriod_power s 1
  unfold f period
  rw [he, Nat.log2_two_pow]
  exact ⟨hr, rfl⟩

theorem f_lt {s : Nat} (h : 0 < s) : f s < s := by
  have h₁ := Nat.one_lt_two_pow (n:=s) (by omega)
  have hl : period s < 2^s :=
    rowPeriod_lt (a:=1) (by rw [Nat.mod_eq_of_lt h₁]; decide)
  rw [(f_spec s).2, Nat.pow_lt_pow_iff_right (by decide)] at hl
  exact hl

/-- Eq. (10), one step. Projection at level f(s) tests divisibility by p_s. -/
theorem R_down (s k : Nat) : R s 1 (k+1) = 0 ↔ R (f s) 1 k = 0 := by
  rw [R, zero_iff]
  change period s ∣ R s 1 k ↔ _
  rw [(f_spec s).2, Nat.dvd_iff_mod_eq_zero, R_project (f_spec s).1]

def iter (g : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => iter g k (g x)

theorem R_start (s : Nat) : R s 1 0 ≠ 0 ↔ 0 < s := by
  cases s with
  | zero => decide
  | succ s =>
    rw [R, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero s))]
    simp

theorem R_iff_iter (s k : Nat) : R s 1 k ≠ 0 ↔ 0 < iter f k s := by
  induction k generalizing s with
  | zero => exact R_start s
  | succ k ih =>
    rw [iter, ← ih, ne_eq, R_down]

theorem R_long {s k : Nat} (h : R s 1 k ≠ 0) : k < s := by
  induction k generalizing s with
  | zero => exact (R_start _).mp h
  | succ k ih =>
    have hi := ih (s:=f s) (fun e => h ((R_down s k).mpr e))
    have hs : 0 < s := Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hi) (f_spec s).1
    exact Nat.lt_of_le_of_lt hi (f_lt hs)

theorem R_period {s k : Nat} (h : R s 1 k ≠ 0) : 1 ≤ s ∧ 2^k ≤ period s := by
  have hl := R_long h
  refine ⟨by omega, ?_⟩
  rw [(f_spec s).2, Nat.pow_le_pow_iff_right (by decide)]
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => exact R_long (s := f s) (k := k) (fun e => h ((R_down s k).mpr e))

theorem R_nonzero_mono {r s k : Nat} (h : r ≤ s) (hr : R r 1 k ≠ 0) : R s 1 k ≠ 0 := by
  intro he
  apply hr
  rw [← R_project h, he, Nat.zero_mod]

theorem LT_orbit (h : LT) (k : Nat) : ∃ s, 0 < s ∧ R s 1 k ≠ 0 := by
  induction k with
  | zero => exact ⟨1, by decide, (R_start _).mpr (by decide)⟩
  | succ k ih =>
    obtain ⟨r, _, hr⟩ := ih
    obtain ⟨s, hs, hp⟩ := h r
    rw [(f_spec s).2, Nat.pow_le_pow_iff_right (by decide)] at hp
    exact ⟨s, hs, fun he => R_nonzero_mono hp hr ((R_down _ _).mp he)⟩

/-- The fixed choice a=1 suffices. No single infinite coherent orbit is used. -/
theorem LT_fixed_row (h : LT) (n : Nat) : ∃ s, 1 ≤ s ∧ gamma s 1 n < s := by
  obtain ⟨s, hs, hr⟩ := LT_orbit h n
  exact ⟨s, hs, (gamma_iff_R _ _ _).mpr hr⟩

theorem LT_to_CL (h : LT) : CL := by
  intro n
  obtain ⟨s, hs, he⟩ := LT_fixed_row h n
  exact ⟨s, 1, hs, by decide, Nat.one_lt_two_pow (by omega), he⟩

/-- Every allowed generator is a left-translation image of the first one. -/
theorem R_from_row {s a k : Nat} (ha : 0 < a) (hb : a < 2^s) (h : R s a k ≠ 0) :
    R s 1 k ≠ 0 := by
  have e := R_image s (a-1) 1 k
  rw [table_one, Nat.sub_add_cancel ha, Nat.mod_eq_of_lt hb] at e
  intro h0
  apply h
  rw [e, h0, table_col_zero]

theorem CL_to_LT (h : CL) : LT := by
  intro k
  obtain ⟨s, a, _, ha, hb, he⟩ := h k
  exact ⟨s, R_period (R_from_row ha hb ((gamma_iff_R _ _ _).mp he))⟩

theorem LT_iff_CL : LT ↔ CL := ⟨LT_to_CL, CL_to_LT⟩

theorem threshold_iff (s t : Nat) : 2^(t+1) ≤ period s ↔ table s 1 (2^t) ≠ 0 := by
  rw [ne_eq, zero_iff]
  change 2^(t+1) ≤ period s ↔ ¬ period s ∣ 2^t
  rw [(f_spec s).2, Nat.pow_le_pow_iff_right (by decide),
    Nat.pow_dvd_pow_iff_le_right (by decide)]
  omega

theorem LT_iff_nonzero :
    LT ↔ ∀ t, ∃ s, 1 ≤ s ∧ table s 1 (2^t) ≠ 0 := by
  constructor
  · intro h t
    obtain ⟨s, hs, hp⟩ := h (t+1)
    exact ⟨s, hs, (threshold_iff _ _).mp hp⟩
  · intro h k
    obtain ⟨s, hs, hp⟩ := h k
    exact ⟨s, hs, Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
      ((threshold_iff _ _).mpr hp)⟩

end Laver
