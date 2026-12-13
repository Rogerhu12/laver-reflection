import LTF.B.Syntax

namespace LTF.B.Fm

universe u

/-- Update one position of an environment. -/
def setAt {α : Type u} (s : Nat → α) (x : Nat) (d : α) : Nat → α :=
  fun i => if i = x then d else s i

/-- Satisfaction over an arbitrary binary relation and logical equality. -/
def Holds {α : Type u} (r : α → α → Prop) (s : Nat → α) : Fm → Prop
  | eq i j => s i = s j
  | mem i j => r (s i) (s j)
  | neg a => ¬ Holds r s a
  | imp a b => Holds r s a → Holds r s b
  | all x a => ∀ d, Holds r (setAt s x d) a

variable {α : Type u} {r : α → α → Prop} {s t : Nat → α}

theorem holds_congr (a : Fm) (h : ∀ i, free i a = true → s i = t i) :
    Holds r s a ↔ Holds r t a := by
  induction a generalizing s t with
  | eq i j | mem i j =>
    simp only [Holds, h i (by simp [free]), h j (by simp [free])]
  | neg a ih => exact not_congr (ih h)
  | imp a b ia ib =>
    exact imp_congr (ia fun i hi => h i (by simp [free, hi]))
      (ib fun i hi => h i (by simp [free, hi]))
  | all x a ih =>
    apply forall_congr'
    intro d
    apply ih
    intro i hi
    by_cases he : i = x
    · simp [setAt, he]
    · simp only [setAt, ite_eq_right he]
      exact h i (by simp [free, he, hi])

/-- An upper bound for the images of the free variables of a formula. -/
def bound (ρ : Nat → Nat) : Fm → Nat
  | eq i j | mem i j => max (ρ i) (ρ j) + 1
  | neg a | all _ a => bound ρ a
  | imp a b => max (bound ρ a) (bound ρ b)

theorem lt_bound (ρ : Nat → Nat) {a : Fm} {i : Nat} (h : a.free i = true) :
    ρ i < a.bound ρ := by
  induction a with
  | eq x y | mem x y =>
    simp [free] at h
    rcases h with rfl|rfl <;> simp only [bound] <;> omega
  | neg a ih => exact ih h
  | imp a b ia ib =>
    simp [free] at h
    simp only [bound]
    rcases h with h|h
    · exact Nat.lt_of_lt_of_le (ia h) (Nat.le_max_left ..)
    · exact Nat.lt_of_lt_of_le (ib h) (Nat.le_max_right ..)
  | all z a ih =>
    exact ih (Bool.and_eq_true_iff.mp h).2

/-- Is z in the image of any free variable other than z? -/
def clash (ρ : Nat → Nat) (z : Nat) (a : Fm) : Bool :=
  (List.range (bound id a)).any fun i => a.free i && (i != z) && (ρ i == z)

theorem clash_iff (ρ : Nat → Nat) (z : Nat) (a : Fm) :
    clash ρ z a = true ↔ ∃ i, a.free i = true ∧ i ≠ z ∧ ρ i = z := by
  simp only [clash, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨i, _, ⟨hf, hn⟩, he⟩
    exact ⟨i, hf, hn, he⟩
  · rintro ⟨i, hf, hn, he⟩
    exact ⟨i, lt_bound id hf, ⟨hf, hn⟩, he⟩

def binder (ρ : Nat → Nat) (z : Nat) (a : Fm) : Nat :=
  if clash ρ z a then a.bound ρ else z

theorem binder_fresh (ρ : Nat → Nat) {z i : Nat} {a : Fm} (hf : a.free i = true)
    (hi : i ≠ z) : ρ i ≠ binder ρ z a := by
  unfold binder
  split
  · exact Nat.ne_of_lt (lt_bound ρ hf)
  · rename_i hn
    exact fun he => hn ((clash_iff ..).mpr ⟨i, hf, hi, he⟩)

/-- Simultaneous capture-avoiding substitution of variables. Under a binder,
    choose a fresh variable exactly when a free image would be captured. -/
def rename (ρ : Nat → Nat) : Fm → Fm
  | eq i j => eq (ρ i) (ρ j)
  | mem i j => mem (ρ i) (ρ j)
  | neg a => neg (rename ρ a)
  | imp a b => imp (rename ρ a) (rename ρ b)
  | all z a =>
    let w := binder ρ z a
    all w (rename (setAt ρ z w) a)

theorem holds_rename (a : Fm) (ρ : Nat → Nat) :
    Holds r s (a.rename ρ) ↔ Holds r (s ∘ ρ) a := by
  induction a generalizing ρ s with
  | eq _ _ | mem _ _ => rfl
  | neg a ih => exact not_congr (ih ρ)
  | imp a b ia ib => exact imp_congr (ia ρ) (ib ρ)
  | all z a ih =>
    simp only [rename, Holds]
    apply forall_congr'
    intro d
    rw [ih]
    apply holds_congr
    intro i hi
    by_cases he : i = z
    · simp [he, setAt]
    · simp [setAt, he, binder_fresh ρ hi he]

/-- Single capture-avoiding substitution. -/
def subCA (x y : Nat) (a : Fm) : Fm := a.rename (setAt id x y)

theorem holds_subCA (x y : Nat) (a : Fm) :
    Holds r s (a.subCA x y) ↔ Holds r (setAt s x (s y)) a := by
  rw [subCA, holds_rename]
  apply holds_congr
  intro i _
  by_cases h : i = x <;> simp [setAt, h]

/-- The exact free support of the result of simultaneous substitution. -/
theorem free_rename (a : Fm) (ρ : Nat → Nat) (j : Nat) :
    (a.rename ρ).free j = true ↔ ∃ i, a.free i = true ∧ ρ i = j := by
  induction a generalizing ρ with
  | eq x y | mem x y =>
    simp only [rename, free, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨x, Or.inl rfl, rfl⟩
      · exact ⟨y, Or.inr rfl, rfl⟩
    · rintro ⟨i, rfl|rfl, h⟩
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  | neg a ih => exact ih ρ
  | imp a b ia ib =>
    simp only [rename, free, Bool.or_eq_true, ia, ib]
    constructor
    · rintro (⟨i, hi, he⟩|⟨i, hi, he⟩)
      · exact ⟨i, Or.inl hi, he⟩
      · exact ⟨i, Or.inr hi, he⟩
    · rintro ⟨i, hi|hi, he⟩
      · exact Or.inl ⟨i, hi, he⟩
      · exact Or.inr ⟨i, hi, he⟩
  | all z a ih =>
    simp only [rename, free, Bool.and_eq_true, bne_iff_ne, ih]
    constructor
    · rintro ⟨hj, i, hf, he⟩
      by_cases h : i = z
      · exact False.elim (hj (by simpa [setAt, h] using he.symm))
      · exact ⟨i, ⟨h, hf⟩, by simpa [setAt, h] using he⟩
    · rintro ⟨i, ⟨h, hf⟩, rfl⟩
      exact ⟨binder_fresh ρ hf h, i, hf, by simp [setAt, h]⟩

@[simp] theorem rename_id (a : Fm) : a.rename id = a := by
  induction a with
  | all z a ih =>
    have h : ¬clash id z a = true := by
      rw [clash_iff]
      rintro ⟨i, _, hi, he⟩
      exact hi he
    have hz : setAt id z z = id := by funext i; by_cases he : i = z <;> simp [setAt, he]
    simp [rename, binder, h, hz, ih]
  | _ => simp_all [rename]

/-- The implementation agrees syntactically with literal substitution
    whenever the latter is free for x. -/
theorem subCA_eq_sub {x y : Nat} {a : Fm} (h : a.safe x y = true) :
    a.subCA x y = a.sub x y := by
  unfold subCA
  induction a with
  | eq _ _ | mem _ _ => rfl
  | neg a ih => exact congrArg neg (ih h)
  | imp a b ia ib =>
    rcases Bool.and_eq_true_iff.mp h with ⟨ha, hb⟩
    simp only [rename, sub, ia ha, ib hb]
  | all z a ih =>
    have hc : ¬clash (setAt id x y) z a = true := by
      rw [clash_iff]
      rintro ⟨i, hf, hi, he⟩
      by_cases hix : i = x
      · subst i
        simp only [setAt, ↓reduceIte] at he
        subst y
        simp [safe, Ne.symm hi, hf] at h
      · exact hi (by simpa [setAt, hix] using he)
    by_cases hz : z = x
    · subst z
      have hs : setAt (setAt id x y) x x = id := by
        funext i
        by_cases hi : i = x <;> simp [setAt, hi]
      simp [rename, binder, hc, hs, sub]
    · have hs : setAt (setAt id x y) z z = setAt id x y := by
        funext i
        by_cases hi : i = z <;> simp [setAt, hi, hz]
      simp only [safe, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
      simp [rename, binder, hc, hs, hz, sub, ih (h.resolve_left hz).2]

theorem holds_sub {x y : Nat} {a : Fm} (h : a.safe x y = true) :
    Holds r s (a.sub x y) ↔ Holds r (setAt s x (s y)) a := by
  rw [← subCA_eq_sub h, holds_subCA]

theorem free_sub {x y : Nat} {a : Fm} (h : a.safe x y = true) (j : Nat) :
    (a.sub x y).free j = true ↔ ∃ i, a.free i = true ∧ setAt id x y i = j := by
  rw [← subCA_eq_sub h, subCA, free_rename]


theorem safe_not_free {x : Nat} {a : Fm} (h : a.free x = false) (y : Nat) :
    a.safe x y = true := by
  induction a with
  | eq _ _ | mem _ _ => rfl
  | neg a ih => exact ih h
  | imp a b ia ib =>
    simp [free] at h
    simp [safe, ia h.1, ib h.2]
  | all z a ih =>
    by_cases hz : z = x
    · simp [safe, hz]
    · simp [free, Ne.symm hz] at h
      simp [safe, h, ih h]

theorem sub_not_free {x : Nat} {a : Fm} (h : a.free x = false) (y : Nat) :
    a.sub x y = a := by
  induction a with
  | eq i j | mem i j =>
    simp [free] at h
    simp [sub, Ne.symm h.1, Ne.symm h.2]
  | neg a ih => exact congrArg neg (ih h)
  | imp a b ia ib =>
    simp [free] at h
    simp [sub, ia h.1, ib h.2]
  | all z a ih =>
    by_cases hz : z = x
    · simp [sub, hz]
    · simp [free, Ne.symm hz] at h
      simp [sub, hz, ih h]

/- Regression tests. The third test forces a second binder to change. Its
   new name must differ from the image of the first bound variable. -/
example : (all 1 (mem 0 1)).safe 0 1 = false := by decide
example : (all 1 (mem 0 1)).subCA 0 1 = all 2 (mem 1 2) := by decide
example : (all 1 (all 2 (mem 0 1))).subCA 0 1 =
    all 2 (all 3 (mem 1 2)) := by decide
example : (all 1 (all 0 (mem 0 1))).subCA 0 1 =
    all 1 (all 0 (mem 0 1)) := by decide

end LTF.B.Fm
