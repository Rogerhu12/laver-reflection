import LTF.A.Model

/-! Reading the shared Peano axioms in arbitrary (possibly nonstandard) models. -/
namespace LTF.A.Model
open Laver.Arith (Term Form Peano)

variable {M : Type} [Ops M]

def le (x y : M) : Prop := lt x y ∨ x = y

variable [IsPA M] {x y z : M}

private def env2 (x y : M) : Fin 2 → M := ext x (fun _ => y)

theorem numeral (j : Nat) : (num (j+1) : M) = S (num j) := by
  have e := IsPA.ax (.numeral j) (n := 0) (M := M) Fin.elim0
  simp only [sat, val] at e
  exact e

theorem succ_ne_zero (x : M) : S x ≠ num 0 := by
  have e := IsPA.ax (.nz (.var 0)) (n := 1) (fun _ => x)
  simp only [sat, val] at e
  exact e

theorem succ_inj (h : S x = S y) : x = y := by
  have e := IsPA.ax (.inj (.var 0) (.var 1)) (env2 x y)
  simp only [sat, val] at e
  exact e h

@[simp] theorem add_zero (x : M) : add x (num 0) = x := by
  have e := IsPA.ax (.add0 (.var 0)) (n := 1) (fun _ => x)
  simp only [sat, val] at e
  exact e

theorem add_succ (x y : M) : add x (S y) = S (add x y) := by
  have e := IsPA.ax (.addS (.var 0) (.var 1)) (env2 x y)
  simp only [sat, val] at e
  exact e

@[simp] theorem mul_zero (x : M) : mul x (num 0) = num 0 := by
  have e := IsPA.ax (.mul0 (.var 0)) (n := 1) (fun _ => x)
  simp only [sat, val] at e
  exact e

theorem mul_succ (x y : M) : mul x (S y) = add (mul x y) x := by
  have e := IsPA.ax (.mulS (.var 0) (.var 1)) (env2 x y)
  simp only [sat, val] at e
  exact e

@[simp] theorem pow_zero (x : M) : pow x (num 0) = num 1 := by
  have e := IsPA.ax (.pow0 (.var 0)) (n := 1) (fun _ => x)
  simp only [sat, val] at e
  exact e

theorem pow_succ (x y : M) : pow x (S y) = mul (pow x y) x := by
  have e := IsPA.ax (.powS (.var 0) (.var 1)) (env2 x y)
  simp only [sat, val] at e
  exact e

theorem lt_iff_add : lt x y ↔ ∃ z, y = add x (S z) := by
  have h := IsPA.ax (.ldef (.var 0) (.var 1)) (env2 x y)
  rw [sat_iff, sat_ex] at h
  exact h

theorem lt_succ_self (x : M) : lt x (S x) :=
  lt_iff_add.mpr ⟨num 0,by rw [add_succ, add_zero]⟩

theorem not_lt_zero (x : M) : ¬ lt x (num 0) := by
  rintro h
  obtain ⟨z,e⟩ := lt_iff_add.mp h
  rw [add_succ] at e
  exact succ_ne_zero _ e.symm

omit [IsPA M] in
theorem le_refl (x : M) : le x x := .inr rfl

omit [IsPA M] in
theorem le_of_lt (h : lt x y) : le x y := .inl h

end LTF.A.Model
