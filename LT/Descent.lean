import LT.Orbit

/-!
A shortcut for the algebraic end of §3. The descent in (21) gives a
well-founded strict relation. That is enough to prove the power-of-two
period of *each* element by induction, without a general classification
theorem for finite monogenic systems. No model-theoretic input is assumed
other than the explicit algebraic hypotheses below.
-/

namespace Laver

universe u

structure Descending (X : Type u) where
  mul : X → X → X
  e : X
  unit : ∀ x, mul e x = x
  absorb : ∀ x, mul x e = e
  distrib : ∀ x y z, mul x (mul y z) = mul (mul x y) (mul x z)
  lower : X → X → Prop
  wf : WellFounded lower
  trans : ∀ {a b c}, lower a b → lower b c → lower a c
  drop : ∀ x y, x ≠ e → lower (mul x y) x

namespace Descending
variable {X : Type u} (A : Descending X)

/-- The left-associated powers, with x₀ chosen to be the left unit. -/
def left (g : X) : Nat → X
  | 0 => A.e
  | i+1 => A.mul (left g i) g

theorem left_succ (g : X) (i : Nat) : A.left g (i+1) = A.mul (A.left g i) g := rfl

theorem left_one (g : X) : A.left g 1 = g := A.unit g

/-- The right-associated powers start at the generator. -/
def right (g : X) : Nat → X
  | 0 => g
  | i+1 => A.mul g (right g i)

theorem left_map (x g : X) (i : Nat) :
    A.mul x (A.left g i) = A.left (A.mul x g) i := by
  induction i with
  | zero => exact A.absorb x
  | succ i ih => rw [left, A.distrib, ih, A.left_succ _ i]

structure Return (g : X) (m : Nat) : Prop where
  pos : 0 < m
  hit : A.left g m = A.e
  before : ∀ j, 0 < j → j < m → A.left g j ≠ A.e

theorem return_exists (g : X) : ∃ m, A.Return g m := by
  have reach (x : X) : ∀ i, 0 < i → A.left g i = x → ∃ j, 0 < j ∧ A.left g j = A.e := by
    induction x using A.wf.induction with
    | h x ih =>
      intro i hi he
      by_cases h : x = A.e
      · exact ⟨i, hi, he.trans h⟩
      exact ih _ (A.drop x g h) (i+1) (Nat.succ_pos _) (by rw [left, he])
  obtain ⟨j, hj, hh⟩ := reach g 1 (by decide) (A.left_one g)
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : ∃ i, 0 < i ∧ i < j ∧ A.left g i = A.e
    · obtain ⟨i,hi,hij,he⟩ := h
      exact ih i hij hi he
    exact ⟨j, hj, hh, fun i hi hij he => h ⟨i,hi,hij,he⟩⟩

theorem left_shift {g : X} {m : Nat} (hit : A.left g m = A.e) (b : Nat) :
    A.left g (m+b) = A.left g b := by
  induction b with
  | zero => exact hit
  | succ b ih => rw [← Nat.add_assoc, left, ih, left]

theorem left_mod {g : X} {m : Nat} (hit : A.left g m = A.e) (b : Nat) :
    A.left g (b % m) = A.left g b := by
  have h (k : Nat) : A.left g (b%m + m*k) = A.left g (b%m) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm _ m, A.left_shift hit, ih]
  have h' := h (b / m)
  rw [Nat.mod_add_div] at h'
  exact h'.symm

theorem return_iff {g : X} {m : Nat} (t : A.Return g m) (b : Nat) :
    A.left g b = A.e ↔ m ∣ b := by
  rw [← A.left_mod t.hit b, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    by_cases hz : b % m = 0
    · exact hz
    exact False.elim (t.before _ (by omega) (Nat.mod_lt b t.pos) h)
  · intro hz; rw [hz, left]

theorem below {g : X} {m : Nat} (t : A.Return g m) {i : Nat}
    (hi : 0 < i) (him : i < m) : A.lower (A.left g (i+1)) g := by
  have h := A.drop _ g (t.before i hi him)
  induction i with
  | zero => omega
  | succ i ih =>
    rw [← left] at h
    by_cases h₀ : i = 0
    · subst i
      rw [Nat.zero_add, A.left_one g] at h
      exact h
    exact A.trans h (ih (by omega) (by omega) (A.drop _ g (t.before i (by omega) (by omega))))

/-- The largest power of two dividing m is defined by the truncated
valuation v m m. This uses only natural number arithmetic. -/
theorem max_pow {m j : Nat} (hm : 0 < m) (h : 2^j ∣ m) : j ≤ v m m := by
  have h' := Nat.le_of_dvd hm h
  have hj : j < 2^j := Nat.lt_two_pow_self
  exact (le_v (by omega : j ≤ m) m).mpr h

theorem return_power (g : X) : ∃ n, A.Return g (2^n) := by
  induction g using A.wf.induction with
  | h g ih =>
    obtain ⟨m,t⟩ := A.return_exists g
    have hm := t.pos
    let r := v m m
    let B := 2^r
    have hb : 0 < B := Nat.two_pow_pos _
    have bd : B ∣ m := (le_v (v_le m m) m).mp (Nat.le_refl _)
    by_cases heq : m = B
    · exact ⟨r, by change A.Return g B; rw [← heq]; exact t⟩
    -- A larger multiple must be strictly greater than 2B.
    have hi : 2 * B < m := by
      by_cases h : m < 2*B
      · exact False.elim (heq (Nat.eq_of_dvd_of_lt_two_mul (by omega) bd h))
      by_cases h' : m = 2*B
      · have h'' : 2^(r+1) ∣ m := by
          rw [Nat.pow_succ, h', Nat.mul_comm 2 B]
          exact Nat.dvd_refl _
        have bad : r+1 ≤ r := max_pow hm h''
        omega
      omega
    let a := m - 2 * B
    have ha : 0 < a := by unfold a; omega
    have hab : a+B < m := by unfold a; omega
    have hda : B ∣ a := Nat.dvd_sub bd (Nat.dvd_mul_left _ _)
    -- For every nonterminal i, the generator of the i-th image has
    -- smaller rank. Its period divides m, hence divides B and a.
    have step (i : Nat) (hi : 0 < i) (hi' : i < m) :
        A.mul (A.left g i) (A.left g B) = A.e ∧
        A.mul (A.left g i) (A.left g (a+1)) = A.left g (i+1) := by
      obtain ⟨j,hj⟩ := ih _ (A.below t hi hi')
      have hd : 2^j ∣ m := by
        apply (A.return_iff hj _).mp
        rw [A.left_succ g i, ← A.left_map, t.hit, A.absorb]
      have hdB : 2^j ∣ B := Nat.pow_dvd_pow _ (max_pow hm hd)
      have hx := (A.return_iff hj _).mpr hdB
      have hy := (A.return_iff hj _).mpr (Nat.dvd_trans hdB hda)
      rw [A.left_map, A.left_map, ← A.left_succ g i, A.left_shift hy, A.left_one]
      exact ⟨hx, rfl⟩
    have line (j : Nat) (hj : 0 < j) (hj' : j ≤ B) :
        A.mul (A.left g a) (A.left g j) = A.left g (a+j) := by
      induction j with
      | zero => omega
      | succ j ihj =>
        by_cases hz : j = 0
        · rw [hz, Nat.zero_add, A.left_one]; rfl
        rw [A.left_succ g j, A.distrib, ihj (by omega) (by omega),
          ← A.left_succ g a, (step (a+j) (by omega) (by omega)).2, Nat.add_assoc]
    exact False.elim (t.before _ (by omega : 0 < a+B) hab
      ((line B hb (Nat.le_refl _)).symm.trans (step a ha (by omega)).1))

end Descending
end Laver
