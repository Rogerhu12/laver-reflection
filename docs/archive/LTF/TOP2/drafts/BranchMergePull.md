import LTF.TOP2.BranchMergeRows
import LTF.TOP2.BranchMergeFormula

/-!
# Reading every fixed formula through least matching

The atomic tests use fresh variables above both arguments. Quantifiers
retain their original variable numbers and see every class.
-/
namespace LTF.TOP2.Branch.Merge
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
variable {α : Type} {r : α → α → Prop}

private def first (i j : Nat) : Fin (i+j+1) := ⟨i,by omega⟩
private def second (i j : Nat) : Fin (i+j+1) := ⟨j,by omega⟩

def pull : Fm → Fm
  | .eq i j => (sameTest (first i j) (second i j)).code.body
  | .mem i j => (throughTest (first i j) (second i j)).code.body
  | .neg f => .neg (pull f)
  | .imp f g => .imp (pull f) (pull g)
  | .all i f => .all i (pull f)

namespace Base
variable (L : Base r)

theorem update (θ : Nat → α) (i : Nat) (x : α) :
    L.cls ∘ setAt θ i x = setAt (L.cls ∘ θ) i (L.cls x) := by
  funext j
  by_cases e : j = i <;> simp [setAt,e]

theorem assign (θ : Nat → L.World) : ∃ η, L.cls ∘ η = θ := by
  have h (i : Nat) := L.rep (θ i)
  exact ⟨fun i => Classical.choose (h i),funext (fun i => Classical.choose_spec (h i))⟩

theorem atPull (f : Fm) (θ : Nat → α) :
    Holds r θ (pull f) ↔ Holds L.mem (L.cls ∘ θ) f := by
  induction f generalizing θ with
  | eq i j =>
    exact ((sameTest (first i j) (second i j)).eval α r θ).trans
      (L.eq_cls (x := θ i) (y := θ j)).symm
  | mem i j =>
    exact ((throughTest (first i j) (second i j)).eval α r θ).trans
      (L.atPair (x := θ i) (y := θ j)).symm
  | neg f ih => exact not_congr (ih θ)
  | imp f g ih jh => exact imp_congr (ih θ) (jh θ)
  | all i f ih =>
    change (∀ x, Holds r (setAt θ i x) (pull f)) ↔
      ∀ X, Holds L.mem (setAt (L.cls ∘ θ) i X) f
    have atArg (x : α) :
        Holds r (setAt θ i x) (pull f) ↔ Holds L.mem (setAt (L.cls ∘ θ) i (L.cls x)) f := by
      rw [ih,L.update]
    constructor
    · intro h X
      obtain ⟨x,rfl⟩ := L.rep X
      exact (atArg x).mp (h x)
    exact fun h x => (atArg x).mpr (h _)

theorem pulledSlice (f : Fm) (cut : B.Valid r (B.ZAx.sep (pull f)).form)
    (θ : Nat → L.World) : G.Slice L.mem (fun X => Holds L.mem (setAt θ 0 X) f) := by
  obtain ⟨η,rfl⟩ := L.assign θ
  apply L.separate
  intro D
  obtain ⟨Y,row⟩ := LTF.TOP2.separate cut η D
  refine ⟨Y,fun x => (row x).trans (and_congr Iff.rfl ?_)⟩
  rw [L.atPull,L.update]

end Base
#print axioms Base.atPull
#print axioms Base.pulledSlice
end LTF.TOP2.Branch.Merge
