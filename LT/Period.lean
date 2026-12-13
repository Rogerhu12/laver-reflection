import LT.Rows

/-!
Projection, doubling, and least positive periods. No part of the construction
assumes that Laver tables exist, or that their first-row periods are unbounded.
-/

namespace Laver

def Regular (d : Nat) : Prop := ∀ a, a < d → op d a d = 0

/-- The input variable is a natural number, so all columns are available. -/
def table (s a b : Nat) : Nat := op (2^s) (a % 2^s) b

theorem projection {D d : Nat} (hd : 0 < d) (hD : 0 < D)
    (hdiv : d ∣ D) (reg : Regular d) :
    ∀ a, a < D → ∀ b, op D a b % d = op d (a % d) b := by
  refine down hD (P := fun a => ∀ b, op D a b % d = op d (a % d) b) ?_ ?_
  · intro b
    simp [Nat.mod_mod_of_dvd b hdiv]
  intro a _ ha ih b
  induction b with
  | zero => simp
  | succ b hb =>
    have h₁ := Nat.mod_lt a hd
    have h₂ := op_lt hd (a % d) b
    rw [op_step ha, ih _ (op_lt hD a b) (op_rise ha b), hb, op_step h₁ b]
    rw [← reduce h₂ (reg _ h₂) (a % d + 1), Nat.mod_add_mod, reduce h₂ (reg _ h₂)]

/-- A nonzero next cell is strictly bigger than a nonzero current cell. -/
theorem rise_next {d a : Nat} (ha : a < d) (i : Nat)
    (hn : op d a (i+1) ≠ 0) : op d a i < op d a (i+1) := by
  have h := op_rise (op_lt (show 0 < d by omega) a i) (a+1)
  rw [op_step ha i] at hn ⊢
  exact h.resolve_left hn

theorem rise_block {d a i : Nat} (ha : a < d) (j : Nat)
    (hn : ∀ l, 0 < l → l ≤ j → op d a (i+l) ≠ 0) :
    op d a i + j ≤ op d a (i+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := ih (fun l h h' => hn l h (by omega))
    have h' := rise_next ha (i+j) (by rw [Nat.add_assoc]; exact hn _ (by omega) (by omega))
    rw [← Nat.add_assoc i]; omega

theorem residue_twice {x d : Nat} (hx : x < d * 2) (h : x % d = 0) : x = 0 ∨ x = d := by
  by_cases h' : x < d
  · rw [Nat.mod_eq_of_lt h'] at h; omega
  rw [Nat.mod_eq_sub_mod (by omega : x ≥ d), Nat.mod_eq_of_lt (by omega : x - d < d)] at h
  omega

theorem double_period {d a p : Nat} (hd : 0 < d) (reg : Regular d)
    (ha : a < d * 2) (hp : FirstZero d (a % d) p) :
    FirstZero (d * 2) a p ∨ FirstZero (d * 2) a (p * 2) := by
  have hD : 0 < d * 2 := by omega
  have proj := projection hd hD (Nat.dvd_mul_right d 2) reg a ha
  have hdvd : ∀ i, op (d*2) a i = 0 → p ∣ i := by
    intro i hi
    apply (hp.iff_dvd (Nat.mod_lt a hd) i).mp
    rw [← proj, hi, Nat.zero_mod]
  have half : ∀ i, 0 < i → i < p → op (d*2) a i ≠ 0 := by
    intro i hi hi' h
    have := Nat.le_of_dvd hi (hdvd i h)
    omega
  by_cases hz : op (d*2) a p = 0
  · exact .inl ⟨hp.pos, hz, half⟩
  have hp0 := hp.pos
  have mid : op (d*2) a p = d := by
    apply Or.resolve_left (residue_twice (op_lt hD a p) _) hz
    rw [proj, hp.at_p]
  have second : ∀ i, 0 < i → i < p → op (d*2) a (p+i) ≠ 0 := by
    intro i hi hi' h
    have h₁ : p ∣ i := (Nat.dvd_add_right (Nat.dvd_refl p)).mp (hdvd _ h)
    have := Nat.le_of_dvd hi h₁
    omega
  right
  refine ⟨by omega, ?_, ?_⟩
  · have endcases := residue_twice (op_lt hD a (p*2))
        (by rw [proj]; exact (hp.iff_dvd (Nat.mod_lt a hd) _).mpr (Nat.dvd_mul_right p 2) :
          op (d*2) a (p*2) % d = 0)
    rcases endcases with h | h
    · exact h
    have hl := rise_block (i:=p) ha p (by
      intro i hi hle
      by_cases heq : i = p
      · rw [heq, ← Nat.mul_two, h]; omega
      exact second i hi (by omega))
    rw [mid, ← Nat.mul_two, h] at hl
    omega
  · intro i hi hi'
    by_cases h : i < p
    · exact half i hi h
    by_cases heq : i = p
    · exact heq.symm ▸ hz
    have := second (i-p) (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega : p ≤ i)] at this
    exact this

theorem periods (s : Nat) :
    ∀ a, a < 2^s → ∃ r, r ≤ s ∧ FirstZero (2^s) a (2^r) := by
  induction s with
  | zero =>
    intro a ha
    simp only [Nat.pow_zero] at ha ⊢
    have h : a = 0 := by omega
    exact ⟨0, Nat.le_refl _, by simp [h]; exact ⟨by decide, by decide, by omega⟩⟩
  | succ s ih =>
    have hd := Nat.two_pow_pos s
    have reg : Regular (2^s) := by
      intro a ha
      obtain ⟨r, hr, hp⟩ := ih a ha
      exact (hp.iff_dvd ha _).mpr (Nat.pow_dvd_pow _ hr)
    intro a ha
    rw [Nat.pow_succ] at ha ⊢
    obtain ⟨r, hr, hp⟩ := ih _ (Nat.mod_lt a hd)
    rcases double_period hd reg ha hp with h | h
    · exact ⟨r, by omega, h⟩
    · exact ⟨r+1, by omega, by rw [Nat.pow_succ]; exact h⟩

theorem regular (s : Nat) : Regular (2^s) := by
  intro a ha
  obtain ⟨r, hr, hp⟩ := periods s a ha
  exact (hp.iff_dvd ha _).mpr (Nat.pow_dvd_pow _ hr)

theorem project {r s : Nat} (h : r ≤ s) (a b : Nat) :
    table s a b % 2^r = table r a b := by
  unfold table
  rw [projection (Nat.two_pow_pos r) (Nat.two_pow_pos s) (Nat.pow_dvd_pow _ h)
      (regular r) _ (Nat.mod_lt a (Nat.two_pow_pos s)), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)]

theorem table_lt (s a b : Nat) : table s a b < 2^s := op_lt (Nat.two_pow_pos s) _ _

@[simp] theorem table_zero (s b : Nat) : table s 0 b = b % 2^s := by simp [table]
@[simp] theorem table_col_zero (s a : Nat) : table s a 0 = 0 := by simp [table]
@[simp] theorem table_mod_left (s a b : Nat) : table s (a % 2^s) b = table s a b := by
  simp [table]
@[simp] theorem table_mod_right (s a b : Nat) : table s a (b % 2^s) = table s a b :=
  reduce (Nat.mod_lt a (Nat.two_pow_pos s)) (regular s _ (Nat.mod_lt a (Nat.two_pow_pos s))) b

theorem table_one (s a : Nat) : table s a 1 = (a+1) % 2^s := by
  unfold table
  rw [op_one (Nat.mod_lt _ (Nat.two_pow_pos s)), Nat.mod_add_mod]

theorem table_step (s a b : Nat) : table s a (b+1) = table s (table s a b) (a+1) := by
  have h : table s (table s a b) (a%2^s+1) = table s (table s a b) (a+1) := by
    rw [← table_mod_right _ _ (a%2^s+1), Nat.mod_add_mod, table_mod_right]
  rw [← h]
  conv => rhs; rw [table, Nat.mod_eq_of_lt (table_lt s a b)]
  exact op_step (Nat.mod_lt a (Nat.two_pow_pos s)) b

/-- A bounded search for the least positive zero, returning the bound if no
earlier zero occurs. No choice principle is needed to select a period. -/
def first (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let p := first test n
    if 0 < p ∧ test p then p else n+1

theorem first_eq {test : Nat → Bool} {p : Nat} (h : 0 < p) (hp : test p = true)
    (he : ∀ i, 0 < i → i < p → test i ≠ true) (n : Nat) (hn : p ≤ n) :
    first test n = p := by
  have early (i : Nat) (hi : i ≤ p) : first test i = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [first, ih (by omega)]
      split
      · rename_i h'
        exact False.elim (he i h'.1 (by omega) h'.2)
      · rfl
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h' : p = n+1
    · rw [← h']; exact early p (Nat.le_refl p)
    rw [first, ih (by omega)]
    simp [h,hp]

def rowPeriod (s a : Nat) : Nat := first (fun b => table s a b == 0) (2^s)
def period (s : Nat) : Nat := rowPeriod s 1

theorem period_spec (s a : Nat) : FirstZero (2^s) (a % 2^s) (rowPeriod s a) := by
  obtain ⟨r, hr, hp⟩ := periods s _ (Nat.mod_lt a (Nat.two_pow_pos s))
  unfold rowPeriod
  rw [first_eq (p:=2^r) (Nat.two_pow_pos _) _ _ _ (Nat.pow_le_pow_right (by decide) hr)]
  · exact hp
  · simpa only [beq_iff_eq] using (show table s a (2^r) = 0 from hp.at_p)
  · intro i hi hi'
    intro he
    exact hp.before _ hi hi' (beq_iff_eq.mp he)

theorem rowPeriod_power (s a : Nat) : ∃ r, r ≤ s ∧ rowPeriod s a = 2^r := by
  obtain ⟨r, hr, hp⟩ := periods s _ (Nat.mod_lt a (Nat.two_pow_pos s))
  exact ⟨r, hr, (period_spec s a).unique hp⟩

theorem zero_iff (s a i : Nat) : table s a i = 0 ↔ rowPeriod s a ∣ i :=
  (period_spec s a).iff_dvd (Nat.mod_lt a (Nat.two_pow_pos s)) i

theorem rowPeriod_dvd (s a : Nat) : rowPeriod s a ∣ 2^s := by
  obtain ⟨r, hr, heq⟩ := rowPeriod_power s a
  rw [heq]; exact Nat.pow_dvd_pow _ hr

theorem rowPeriod_double (s a : Nat) :
    rowPeriod (s+1) a = rowPeriod s a ∨ rowPeriod (s+1) a = rowPeriod s a * 2 := by
  have h := double_period (p := rowPeriod s a) (Nat.two_pow_pos s) (regular s)
    (Nat.mod_lt a (Nat.mul_pos (Nat.two_pow_pos s) (by decide : 0 < 2)))
  rw [← Nat.pow_succ, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ s))] at h
  rcases h (period_spec s a) with hp | hp
  · exact .inl ((period_spec _ _).unique hp)
  · exact .inr ((period_spec _ _).unique hp)

/-- The positive-input notion of shift in §1.1. -/
def Shift (f : Nat → Nat) (p : Nat) := ∀ i, 0 < i → f (i+p) = f i

theorem shift_iff (s a p : Nat) : Shift (table s a) p ↔ rowPeriod s a ∣ p := by
  rw [← zero_iff]
  constructor
  · intro h
    have h' := h (2^s) (Nat.two_pow_pos s)
    have h₀ : table s a (2^s) = 0 := (zero_iff _ _ _).mpr (rowPeriod_dvd s a)
    rw [h₀, Nat.add_comm, ← table_mod_right, Nat.add_mod_right, table_mod_right] at h'
    exact h'
  · intro hp i _
    rw [Nat.add_comm]
    exact restart (Nat.mod_lt a (Nat.two_pow_pos s)) hp i

theorem least_shift (s a : Nat) :
    0 < rowPeriod s a ∧ Shift (table s a) (rowPeriod s a) ∧
      ∀ p, 0 < p → Shift (table s a) p → rowPeriod s a ≤ p :=
  ⟨(period_spec s a).pos, (shift_iff _ _ _).mpr (Nat.dvd_refl _),
    fun _ hp h => Nat.le_of_dvd hp ((shift_iff _ _ _).mp h)⟩

end Laver
