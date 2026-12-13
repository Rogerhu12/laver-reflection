import Std

/-!
Basic recursion for classical Laver tables. The last index is represented by
zero. Rows are constructed using a decreasing amount of fuel. The proofs
below remove that auxiliary argument from the mathematical equations.
-/

namespace Laver

/-- Induct downwards on nonzero indices below d, treating zero separately. -/
theorem down {d : Nat} (_hd : 0 < d) {P : Nat → Prop} (zero : P 0)
    (step : ∀ a, 0 < a → a < d → (∀ x, x < d → (x = 0 ∨ a < x) → P x) → P a) :
    ∀ a, a < d → P a := by
  have aux (k : Nat) : ∀ a, a < d → d ≤ a + k → P a := by
    induction k with
    | zero => intro a ha h; omega
    | succ k ih =>
      intro a ha h
      by_cases h0 : a = 0
      · exact h0.symm ▸ zero
      · apply step a (by omega) ha
        intro x hx h'
        rcases h' with rfl | h'
        · exact zero
        · exact ih x hx (by omega)
  exact fun a ha => aux d a ha (by omega)

/-- Recursion along a row, with the first column indexed by 0. -/
def walk (step : Nat → Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => step (walk step b)

/-- Fuel exhaustion at a nonzero row is never used by the final operation. -/
def rows (d : Nat) : Nat → Nat → Nat → Nat
  | 0, a, b => if a = 0 then b % d else 0
  | n + 1, a, b =>
    if a = 0 then b % d else walk (fun x => rows d n x (a+1)) b

def op (d a b : Nat) : Nat := rows d d a b

@[simp] theorem rows_zero (d n b : Nat) : rows d n 0 b = b % d := by
  cases n <;> simp [rows]

@[simp] theorem rows_col_zero (d n a : Nat) : rows d n a 0 = 0 := by
  cases n <;> simp [rows, walk]

theorem rows_step (d n b : Nat) {a : Nat} (ha : a ≠ 0) :
    rows d (n+1) a (b+1) = rows d n (rows d (n+1) a b) (a+1) := by
  simp [rows, ha, walk]

theorem rows_lt {d : Nat} (hd : 0 < d) (n a b : Nat) : rows d n a b < d := by
  induction n generalizing a b with
  | zero => simp only [rows]; split <;> first | exact Nat.mod_lt _ hd | exact hd
  | succ n ih =>
    by_cases ha : a = 0
    · rw [ha, rows_zero]; exact Nat.mod_lt _ hd
    cases b with
    | zero => simpa
    | succ b => rw [rows_step d n b ha]; exact ih _ _

theorem rows_rise {d : Nat} (hd : 0 < d) (n : Nat) {a : Nat} (ha : a < d) (b : Nat) :
    rows d n a b = 0 ∨ a < rows d n a b := by
  induction n generalizing a b with
  | zero =>
    by_cases h : a = 0
    · rw [h]; omega
    simp [rows, h]
  | succ n ih =>
    by_cases h : a = 0
    · rw [h]; omega
    induction b with
    | zero => simp
    | succ b hb =>
      rw [rows_step d n b h]
      rcases hb with h0 | hlt
      · rw [h0, rows_zero]
        by_cases h1 : a + 1 = d
        · simp [h1]
        · rw [Nat.mod_eq_of_lt (by omega : a + 1 < d)]; omega
      · have := ih (rows_lt hd (n+1) a b) (a+1)
        omega

theorem rows_stable {d : Nat} (hd : 0 < d) (n : Nat) {a : Nat}
    (ha : a < d) (h : d ≤ a + n) (b : Nat) :
    rows d (n+1) a b = rows d n a b := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    by_cases h0 : a = 0
    · simp [h0]
    induction b with
    | zero => simp
    | succ b hb =>
      rw [rows_step d (n+1) b h0, hb, rows_step d n b h0]
      rcases rows_rise hd (n+1) ha b with h1 | h1
      · simp [h1]
      exact ih (rows_lt hd _ _ _) (by omega) _

@[simp] theorem op_zero (d b : Nat) : op d 0 b = b % d := rows_zero _ _ _
@[simp] theorem op_col_zero (d a : Nat) : op d a 0 = 0 := rows_col_zero _ _ _

theorem op_lt {d : Nat} (hd : 0 < d) (a b : Nat) : op d a b < d :=
  rows_lt hd d a b

theorem op_rise {d a : Nat} (ha : a < d) (b : Nat) : op d a b = 0 ∨ a < op d a b :=
  rows_rise (by omega) d ha b

theorem op_step_pos {d a : Nat} (ha : a < d) (h0 : a ≠ 0) (b : Nat) :
    op d a (b+1) = op d (op d a b) (a+1) := by
  have hd : 0 < d := by omega
  unfold op
  rw [← rows_stable hd d ha (by omega) (b+1), rows_step d d b h0,
      rows_stable hd d ha (by omega)]

theorem op_one {d a : Nat} (ha : a < d) : op d a 1 = (a+1) % d := by
  by_cases h : a = 0
  · simp [h]
  rw [op_step_pos ha h 0, op_col_zero, op_zero]

theorem op_step {d a : Nat} (ha : a < d) (b : Nat) :
    op d a (b+1) = op d (op d a b) (a+1) := by
  by_cases h : a = 0
  · subst a
    rw [op_zero, op_zero, op_one (Nat.mod_lt _ ha), Nat.mod_add_mod]
  exact op_step_pos ha h b

/-- Return to zero is sufficient to restart a whole row. -/
theorem restart {d a p : Nat} (ha : a < d) (hp : op d a p = 0) (b : Nat) :
    op d a (p+b) = op d a b := by
  induction b with
  | zero => simpa
  | succ b ih => rw [← Nat.add_assoc, op_step ha, ih, op_step ha b]

theorem reduce {d a p : Nat} (ha : a < d) (hp : op d a p = 0) (b : Nat) :
    op d a (b % p) = op d a b := by
  have aux (k : Nat) : op d a (b % p + p*k) = op d a (b % p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm _ p, restart ha hp, ih]
  have := aux (b / p)
  rw [Nat.mod_add_div] at this
  exact this.symm

/-- A description suited to the doubling argument. -/
structure FirstZero (d a p : Nat) : Prop where
  pos : 0 < p
  at_p : op d a p = 0
  before : ∀ i, 0 < i → i < p → op d a i ≠ 0

theorem FirstZero.iff_dvd {d a p : Nat} (hp : FirstZero d a p) (ha : a < d)
    (b : Nat) : op d a b = 0 ↔ p ∣ b := by
  rw [← reduce ha hp.at_p b, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    by_cases h' : b % p = 0
    · exact h'
    exact False.elim (hp.before _ (by omega) (Nat.mod_lt b hp.pos) h)
  · intro h
    rw [h, op_col_zero]

theorem FirstZero.unique {d a p q : Nat} (hp : FirstZero d a p) (hq : FirstZero d a q) :
    p = q := by
  have h₁ : ¬p < q := fun h => hq.before p hp.pos h hp.at_p
  have h₂ : ¬q < p := fun h => hp.before q hq.pos h hq.at_p
  omega

end Laver
