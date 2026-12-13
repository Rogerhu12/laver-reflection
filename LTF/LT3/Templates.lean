import LTF.LT3.Collapse

/-! Classify the actual set templates under H5's fixed interpretation.
The reduction is a theorem for all models of PA and all assignments.
The two graph-entry obstructions are exposed independently of the
assembly that uses T10. -/
namespace LTF.LT3
open Laver.Arith LTF.A.Model LTF.L1
open LTF.Endpoint (a)
open LTF.B.EmbeddingFormula

set_option maxRecDepth 4096

def erase : B.Fm → Bool
  | .eq _ _ | .mem _ _ => false
  | .neg p => !(erase p)
  | .imp p q => !(erase p) || erase q
  | .all _ p => erase p

private theorem negBool (u : Bool) : (¬ u = true) ↔ (!u) = true := by
  cases u <;> simp

private theorem impBool (u v : Bool) : (u = true → v = true) ↔ (!u || v) = true := by
  cases u <;> cases v <;> simp

theorem interpretAt {M : Type} [Ops M] [IsPA M] (j : Nat) (ρ : Fin (8+j) → M)
    (σ : Nat → Fin (8+j)) (p : B.Fm) :
    sat ρ (Top.interpret a j σ p) ↔ erase p = true := by
  induction p generalizing j with
  | eq x y =>
    rw [Top.interpret,erase]
    exact iff_of_false (noEq j ρ (σ x) (σ y)) (by decide)
  | mem x y =>
    rw [Top.interpret,erase]
    exact iff_of_false (noMem j ρ (σ x) (σ y)) (by decide)
  | neg p ih =>
    rw [Top.interpret,erase,sat,ih,negBool]
  | imp p q hp hq =>
    rw [Top.interpret,erase,sat,hp,hq,impBool]
  | all x p ih =>
    rw [Top.interpret,erase,sat]
    let τ : Nat → Fin (8+(j+1)) := fun i => if i = x then 0 else (σ i).succ
    constructor
    · intro h
      exact (ih (j+1) (ext bottom ρ) τ).mp (h bottom (typed (j+1) _ 0))
    · intro h y _
      exact (ih (j+1) (ext y ρ) τ).mpr h

variable {j : Nat}

theorem partYes {Γ : Context (8+j)} (p : B.ArithGraph.Scoped j)
    (ok : erase p.body = true) : Proof Γ (Top.part a j p) :=
  by
    apply I.consequence
    intro M _ _ ρ _
    rw [Top.part,interpretAt]
    exact ok

theorem partNo {Γ : Context (8+j)} (p : B.ArithGraph.Scoped j)
    (bad : erase p.body = false) : Proof Γ (.neg (Top.part a j p)) := by
  apply I.consequence
  intro M _ _ ρ _ h
  unfold Top.part at h
  rw [interpretAt,bad] at h
  contradiction

theorem noSource : Proof [] (.neg (Top.sourceRank a)) :=
  partNo (j := 6) (rankStage 1 3) rfl

theorem noTarget : Proof [] (.neg (Top.targetRank a)) :=
  partNo (j := 6) (rankStage 2 4) rfl

theorem noEntry : Proof [] (.neg (Top.initialEntry a)) :=
  partNo (j := 10) (B.ArithGraph.entry 7 8 9) rfl

theorem noMove : Proof [] (.neg (Top.moved a)) :=
  partNo (j := 10) (firstMoved 5 1 9) rfl

variable {Ω : Context 18}

theorem t21 : Proof Ω (Top.typedRun a) := by
  apply I.consequence
  intro M _ _ ρ _
  simp only [Top.typedRun,sat_and]
  exact ⟨typed 10 ρ 3,typed 10 ρ 2,typed 10 ρ 1,typed 10 ρ 0⟩

theorem t22 : Proof Ω (Top.successor a) :=
  partYes (j := 10) (B.ArithGraph.successor 0 6) rfl

theorem t23 : Proof Ω (Top.sequenceGraph a) :=
  partYes (j := 10) (mapsTo 7 6 1) rfl

theorem t24 : Proof Ω (Top.zeroIndex a) :=
  partYes (j := 10) (B.ArithGraph.numeral 0 8) rfl

theorem t27 : Proof Ω (Top.iteration a) := by
  apply I.consequence
  intro M _ _ ρ _ i _ hi
  exact (noMem 11 (ext i ρ) 0 10 hi).elim

end LTF.LT3
