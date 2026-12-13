import LTF.A.ArithmeticBasic
import LTF.A.Definable

/-! Elementary arithmetic in any model of the shared Peano axioms.
Induction is applied only to formulas with a definability proof. -/
namespace LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {x y z a b : M}

@[simp] theorem zero_add (x : M) : add (num 0) x = x := by
  apply induction_on (P := fun t : M => add (num 0) t = t) x (by definable)
  · exact add_zero _
  · intro t ih; rw [add_succ, ih]

theorem succ_add (x y : M) : add (S x) y = S (add x y) := by
  apply induction_on (P := fun t : M => add (S x) t = S (add x t)) y (by definable)
  · rw [add_zero,add_zero]
  · intro t ih; rw [add_succ,ih,add_succ]

theorem add_comm (x y : M) : add x y = add y x := by
  apply induction_on (P := fun t : M => add x t = add t x) y (by definable)
  · rw [add_zero,zero_add]
  · intro t ih; rw [add_succ,ih,succ_add]

theorem add_assoc (x y z : M) : add (add x y) z = add x (add y z) := by
  apply induction_on (P := fun t : M => add (add x y) t = add x (add y t)) z (by definable)
  · rw [add_zero,add_zero]
  · intro t ih; rw [add_succ,ih,add_succ,add_succ]

theorem add_right_cancel (h : add x a = add y a) : x = y := by
  revert h
  apply induction_on (P := fun t : M => add x t = add y t → x = y) a (by definable)
  · rw [add_zero,add_zero]; exact id
  · intro t ih e; rw [add_succ,add_succ] at e; exact ih (succ_inj e)

theorem add_left_cancel (h : add a x = add a y) : x = y := by
  rw [add_comm a x,add_comm a y] at h
  exact add_right_cancel h

@[simp] theorem zero_mul (x : M) : mul (num 0) x = num 0 := by
  apply induction_on (P := fun t : M => mul (num 0) t = num 0) x (by definable)
  · exact mul_zero _
  · intro t ih; rw [mul_succ, ih, add_zero]

theorem mul_add (x y z : M) : mul x (add y z) = add (mul x y) (mul x z) := by
  apply induction_on (P := fun t : M => mul x (add y t) = add (mul x y) (mul x t)) z (by definable)
  · rw [add_zero,mul_zero,add_zero]
  · intro t ih; rw [add_succ,mul_succ,ih,mul_succ,add_assoc]

theorem succ_mul (x y : M) : mul (S x) y = add (mul x y) y := by
  apply induction_on (P := fun t : M => mul (S x) t = add (mul x t) t) y (by definable)
  · rw [mul_zero,mul_zero,add_zero]
  · intro t ih
    rw [mul_succ,ih,mul_succ,add_succ,add_succ,add_assoc,add_assoc,add_comm t x]

theorem mul_comm (x y : M) : mul x y = mul y x := by
  apply induction_on (P := fun t : M => mul x t = mul t x) y (by definable)
  · rw [mul_zero,zero_mul]
  · intro t ih; rw [mul_succ,ih,succ_mul]

theorem add_mul (x y z : M) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm,mul_add,mul_comm z x,mul_comm z y]

theorem mul_assoc (x y z : M) : mul (mul x y) z = mul x (mul y z) := by
  apply induction_on (P := fun t : M => mul (mul x y) t = mul x (mul y t)) z (by definable)
  · rw [mul_zero,mul_zero,mul_zero]
  · intro t ih; rw [mul_succ,ih,mul_succ,mul_add]

@[simp] theorem mul_one (x : M) : mul x (num 1) = x := by
  rw [numeral 0,mul_succ,mul_zero,zero_add]

@[simp] theorem one_mul (x : M) : mul (num 1) x = x := by
  rw [mul_comm,mul_one]

theorem mul_two (x : M) : mul x (num 2) = add x x := by
  rw [numeral 1,mul_succ,mul_one]

theorem two_mul (x : M) : mul (num 2) x = add x x := by
  rw [mul_comm,mul_two]

theorem pow_add (x y z : M) : pow x (add y z) = mul (pow x y) (pow x z) := by
  apply induction_on (P := fun t : M => pow x (add y t) = mul (pow x y) (pow x t)) z (by definable)
  · rw [add_zero,pow_zero,mul_one]
  · intro t ih; rw [add_succ,pow_succ,ih,pow_succ,mul_assoc]

theorem zero_or_succ (x : M) : x = num 0 ∨ ∃ y, x = S y := by
  apply induction_on (P := fun t : M => t = num 0 ∨ ∃ y, t = S y) x (by definable)
  · exact .inl rfl
  · exact fun t _ => .inr ⟨t,rfl⟩

theorem lt_of_add_pos (x y : M) : lt x (add x (S y)) := lt_iff_add.mpr ⟨y,rfl⟩

theorem lt_irrefl (x : M) : ¬ lt x x := by
  intro h
  obtain ⟨z,hz⟩ := lt_iff_add.mp h
  exact succ_ne_zero z (add_left_cancel (hz.symm.trans (add_zero x).symm))

theorem lt_trans (h : lt x y) (k : lt y z) : lt x z := by
  obtain ⟨u,rfl⟩ := lt_iff_add.mp h
  obtain ⟨v,rfl⟩ := lt_iff_add.mp k
  exact lt_iff_add.mpr ⟨add (S u) v,by rw [add_assoc,add_succ]⟩

theorem lt_asymm (h : lt x y) : ¬ lt y x := fun k => lt_irrefl _ (lt_trans h k)

theorem zero_lt_succ (x : M) : lt (num 0) (S x) := by
  exact lt_iff_add.mpr ⟨x,(zero_add _).symm⟩

theorem zero_lt_one : lt (num 0 : M) (num 1) := by
  rw [numeral 0]; exact zero_lt_succ _

theorem zero_lt_two : lt (num 0 : M) (num 2) := by
  rw [numeral 1]; exact zero_lt_succ _

theorem zero_le (x : M) : le (num 0) x := by
  rcases zero_or_succ x with rfl|⟨t,rfl⟩
  · exact le_refl _
  · exact .inl (zero_lt_succ _)

theorem lt_of_lt_of_le (h : lt x y) (k : le y z) : lt x z := by
  rcases k with k|rfl
  · exact lt_trans h k
  · exact h

theorem lt_of_le_of_lt (h : le x y) (k : lt y z) : lt x z := by
  rcases h with h|rfl
  · exact lt_trans h k
  · exact k

theorem le_trans (h : le x y) (k : le y z) : le x z := by
  rcases h with h|rfl
  · exact .inl (lt_of_lt_of_le h k)
  · exact k

theorem succ_le_of_lt (h : lt x y) : le (S x) y := by
  obtain ⟨u,rfl⟩ := lt_iff_add.mp h
  rcases zero_or_succ u with rfl|⟨u,rfl⟩
  · exact .inr (by rw [add_succ,add_zero])
  · exact .inl (lt_iff_add.mpr ⟨u,by rw [succ_add,add_succ]⟩)

theorem lt_trichotomy (x y : M) : lt x y ∨ x = y ∨ lt y x := by
  apply induction_on (P := fun t : M => lt t y ∨ t = y ∨ lt y t) x (by definable)
  · exact (zero_le y).elim Or.inl (fun e => .inr (.inl e))
  · intro t ih
    rcases ih with h|e|h
    · exact (succ_le_of_lt h).elim Or.inl (fun f => .inr (.inl f))
    · subst y; exact .inr (.inr (lt_succ_self t))
    · exact .inr (.inr (lt_trans h (lt_succ_self _)))

theorem le_of_not_lt (h : ¬ lt y x) : le x y :=
  (lt_trichotomy x y).elim Or.inl (fun g => .inr (g.resolve_right h))

theorem not_lt_of_le (h : le x y) : ¬ lt y x :=
  fun e => lt_irrefl _ (lt_of_lt_of_le e h)

theorem le_antisymm (h : le x y) (k : le y x) : x = y := h.resolve_left (not_lt_of_le k)

theorem lt_succ : lt x (S y) ↔ lt x y ∨ x = y := by
  constructor
  · intro h
    apply le_of_not_lt
    intro k
    exact lt_irrefl _ (lt_of_lt_of_le h (succ_le_of_lt k))
  · exact fun h => lt_of_le_of_lt h (lt_succ_self _)

theorem succ_lt_succ (h : lt x y) : lt (S x) (S y) := lt_succ.mpr (succ_le_of_lt h)

theorem le_add_right (x y : M) : le x (add x y) := by
  rcases zero_or_succ y with rfl|⟨y,rfl⟩
  · exact .inr (add_zero x).symm
  · exact .inl (lt_of_add_pos x y)

theorem le_add_left (x y : M) : le y (add x y) := by rw [add_comm]; exact le_add_right _ _

theorem add_lt_add_left (h : lt x y) (a : M) : lt (add a x) (add a y) := by
  obtain ⟨u,rfl⟩ := lt_iff_add.mp h
  exact lt_iff_add.mpr ⟨u,(add_assoc _ _ _).symm⟩

theorem add_lt_add_right (h : lt x y) (a : M) : lt (add x a) (add y a) := by
  rw [add_comm x,add_comm y]; exact add_lt_add_left h _

theorem add_le_add_left (h : le x y) (a : M) : le (add a x) (add a y) := by
  rcases h with h|rfl
  · exact .inl (add_lt_add_left h _)
  · exact le_refl _

theorem add_le_add_right (h : le x y) (a : M) : le (add x a) (add y a) := by
  rw [add_comm x,add_comm y]; exact add_le_add_left h _

theorem lt_add_of_pos_right (x : M) (h : lt (num 0) y) : lt x (add x y) := by
  simpa only [add_zero] using add_lt_add_left h x

theorem lt_add_of_pos_left (h : lt (num 0) x) (y : M) : lt y (add x y) := by
  rw [add_comm]; exact lt_add_of_pos_right _ h

theorem pos_is_succ (h : lt (num 0) x) : ∃ t, x = S t := by
  obtain ⟨t,e⟩ := lt_iff_add.mp h
  rw [zero_add] at e
  exact ⟨t,e⟩

theorem mul_pos (h : lt (num 0) x) (k : lt (num 0) y) : lt (num 0) (mul x y) := by
  obtain ⟨t,rfl⟩ := pos_is_succ k
  rw [mul_succ]
  exact lt_of_lt_of_le h (le_add_left ..)

theorem mul_lt_mul_of_pos_left (h : lt x y) (k : lt (num 0) a) : lt (mul a x) (mul a y) := by
  obtain ⟨t,rfl⟩ := lt_iff_add.mp h
  rw [mul_add]
  exact lt_add_of_pos_right _ (mul_pos k (zero_lt_succ _))

theorem mul_lt_mul_of_pos_right (h : lt x y) (k : lt (num 0) a) : lt (mul x a) (mul y a) := by
  rw [mul_comm x, mul_comm y]
  exact mul_lt_mul_of_pos_left h k

theorem mul_le_mul_left (h : le x y) (a : M) : le (mul a x) (mul a y) := by
  rcases h with h|rfl
  · rcases zero_le a with k|e
    · exact .inl (mul_lt_mul_of_pos_left h k)
    · rw [← e,zero_mul,zero_mul]; exact le_refl _
  · exact le_refl _

theorem mul_le_mul_right (h : le x y) (a : M) : le (mul x a) (mul y a) := by
  rw [mul_comm x, mul_comm y]
  exact mul_le_mul_left h _

theorem mul_left_cancel (k : lt (num 0) a) (h : mul a x = mul a y) : x = y := by
  rcases lt_trichotomy x y with e|e|e
  · have w := mul_lt_mul_of_pos_left e k
    rw [h] at w
    exact False.elim (lt_irrefl _ w)
  · exact e
  · have w := mul_lt_mul_of_pos_left e k
    rw [h] at w
    exact False.elim (lt_irrefl _ w)

theorem le_mul_of_pos_right (x : M) (k : lt (num 0) y) : le x (mul x y) := by
  obtain ⟨t,rfl⟩ := pos_is_succ k
  rw [mul_succ]; exact le_add_left _ _

theorem le_mul_of_pos_left (h : lt (num 0) x) (y : M) : le y (mul x y) := by
  rw [mul_comm]; exact le_mul_of_pos_right _ h

theorem pow_pos (h : lt (num 0) x) (y : M) : lt (num 0) (pow x y) := by
  apply induction_on (P := fun t : M => lt (num 0) (pow x t)) y (by definable)
  · rw [pow_zero]; exact zero_lt_one
  · intro t ih; rw [pow_succ]; exact mul_pos ih h

theorem two_pow_pos (x : M) : lt (num 0) (pow (num 2) x) := pow_pos zero_lt_two x

theorem two_pow_succ (x : M) : pow (num 2) (S x) = add (pow (num 2) x) (pow (num 2) x) := by
  rw [pow_succ,mul_two]

theorem pow_lt_pow_two (h : lt x y) : lt (pow (num 2) x) (pow (num 2) y) := by
  obtain ⟨z,rfl⟩ := lt_iff_add.mp h
  rw [add_succ,two_pow_succ,pow_add]
  exact lt_of_le_of_lt (le_mul_of_pos_right _ (two_pow_pos _))
    (lt_add_of_pos_right _ (mul_pos (two_pow_pos _) (two_pow_pos _)))

theorem pow_le_pow_two (h : le x y) : le (pow (num 2) x) (pow (num 2) y) := by
  rcases h with h|rfl
  · exact .inl (pow_lt_pow_two h)
  · exact le_refl _

theorem lt_two_pow_self (x : M) : lt x (pow (num 2) x) := by
  apply induction_on (P := fun t : M => lt t (pow (num 2) t)) x (by definable)
  · rw [pow_zero]; exact zero_lt_one
  · intro t ih
    rw [two_pow_succ]
    exact lt_of_le_of_lt (succ_le_of_lt ih) (lt_add_of_pos_right _ (two_pow_pos _))

theorem fst_lt_pair (x y : M) : lt x (pair x y) :=
  lt_of_lt_of_le (lt_two_pow_self x) (le_mul_of_pos_right _ (zero_lt_succ _))

theorem snd_lt_pair (x y : M) : lt y (pair x y) := by
  unfold pair
  rw [two_mul y]
  exact lt_of_lt_of_le (lt_succ.mpr (le_add_right _ _)) (le_mul_of_pos_left (two_pow_pos _) _)

theorem pair_pos (x y : M) : lt (num 0) (pair x y) :=
  lt_of_le_of_lt (zero_le _) (fst_lt_pair x y)

theorem pair_lt_pair (h : lt x a) (k : lt y b) : lt (pair x y) (pair a b) :=
  lt_trans (mul_lt_mul_of_pos_right (pow_lt_pow_two h) (zero_lt_succ _))
    (mul_lt_mul_of_pos_left (succ_lt_succ (mul_lt_mul_of_pos_left k zero_lt_two)) (two_pow_pos _))

theorem pair_bound {c a B : M} (hc : lt c B) (ha : lt a B) : lt (pair c a) (pair B B) :=
  pair_lt_pair hc ha

end LTF.A.Model
