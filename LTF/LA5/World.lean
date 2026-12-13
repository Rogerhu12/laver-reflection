import LTF.LA5.Collapse
import LTF.LA5.Diagram

/-! Eliminate the dependence of a sparse sign diagram on the bottom
frame. The two masks, the assignment codes and every challenge remain
internal to the given PA model. -/
namespace LTF.LA5
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.F.Joint.Decode (signAt)
open LTF.G.UnitPA.Coded (sat_read)
open LaverReflection (T slot N each someF no both eitherF arr eqn iffF less)

set_option maxRecDepth 4096
set_option pp.proofs false
set_option maxHeartbeats 120000

variable {M : Type} [Ops M] {n : Nat}

variable [IsPA M]

private theorem total (ρ : Fin n → M) (f : Signs.Frame) (x : T) :
    sat ρ (Signs.unary f (Raw.well Signs.interior) x n) := by
  rw [Signs.unary,sat_sub]
  let σ := fun i => val ρ (f i n)
  have e : (fun j => val ρ (Fin.cases (x n) (fun i => f i n) j)) = ext (val ρ (x n)) σ := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [e]
  exact well σ _

private theorem impossible (ρ : Fin n → M) (f : Signs.Frame) (x y : T) :
    ¬sat ρ (Signs.binary f (Raw.sim Signs.interior) x y n) := by
  rw [Signs.binary,sat_sub]
  let σ := fun i => val ρ (f i n)
  have e : (fun j => val ρ (Fin.cases (x n) (Fin.cases (y n) (fun i => f i n)) j)) =
      ext (val ρ (x n)) (ext (val ρ (y n)) σ) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) k <;> rfl
  rw [e]
  exact noSim σ _ _

theorem domAt (ρ : Fin n → M) (u i x : T) :
    sat ρ ((Signs.bottom u i).dom x n) := total ρ (Signs.frameAt u i (N 0) (N 0)) x

theorem sameAt (ρ : Fin n → M) (u i x y : T) :
    ¬sat ρ ((Signs.bottom u i).same x y n) := impossible ρ (Signs.frameAt u i (N 0) (N 0)) x y

theorem memAt (ρ : Fin n → M) (u i x y : T) :
    ¬sat ρ ((Signs.bottom u i).mem x y n) := by
  simp only [Signs.bottom,Signs.quotient,someF,both,sat_ex,sat_and]
  rintro ⟨v,_,_,h⟩
  exact impossible (ext v ρ) (Signs.frameAt u i (N 0) (N 0)) (slot n) x h

theorem assigned (ρ : Fin n → M) (u i e : T) :
    sat ρ (Signs.assignment (Signs.bottom u i) e n) := by
  intro j x _
  exact domAt (ext x (ext j ρ)) u i (slot (n+1))

end LTF.LA5
