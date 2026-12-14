import LTF.TOP2.LabelBounds

/-! The bounds can be supplied as arbitrary elements of a PA model
while the formula keeps its original variables and parameters. -/
namespace LTF.TOP2.LabelOperation
open Laver.Arith LTF.A.Model
variable {M : Type} [Ops M] {n : Nat}

private def insertBounds : Laver.Arith.Sub (n+3) ((n+3)+3) :=
  Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (.var 2)
    (fun i => .var (param 6 i))))

private theorem sat_insertBounds (ρ : Fin n → M) (Q X Y q x y : M) (p : Form (n+3)) :
    sat (ext y (ext x (ext q (ext Q (ext X (ext Y ρ)))))) (p.sub insertBounds) ↔
      sat (ext y (ext x (ext q ρ))) p := by
  rw [sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  refine Fin.cases ?_ (fun l => ?_) k <;> rfl

theorem internalAt [IsPA M] (ρ : Fin n → M) (Q X Y : M) (p : Form (n+3)) :
    ∃ t : M, lt t (pow (num 2) (pair Q (pair X Y))) ∧
      ∀ q x y, bit t (pair q (pair x y)) ↔
        lt q Q ∧ lt x X ∧ lt y Y ∧ sat (ext y (ext x (ext q ρ))) p := by
  obtain ⟨t,ht,get⟩ := internal (ext Q (ext X (ext Y ρ))) (.var 0) (.var 1) (.var 2)
    (p.sub insertBounds)
  refine ⟨t,ht,fun q x y => ?_⟩
  have value := get q x y
  rw [sat_insertBounds] at value
  exact value

#print axioms internalAt
end LTF.TOP2.LabelOperation
