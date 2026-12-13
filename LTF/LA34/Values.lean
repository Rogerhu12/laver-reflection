import LTF.Endpoint.Fixed
import LTF.LA34.Rules
import LTF.B.Classify

/-! Evaluate the actual masks of Endpoint.Signs on an arbitrary PA
model. At the bottom, neither atomic test can succeed. The interpretation
still enforces both visits at implication and actual assignment updates
at a universal, including the counterexample for a negative universal. -/
namespace LTF.LA34
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.Endpoint.Signs (Frame)
open LaverReflection (T slot N)
open LTF.G.UnitPA.Coded (sat_read)
open LTF.F.Joint.Decode (signAt)

set_option maxRecDepth 4096
set_option maxHeartbeats 300000

variable {M : Type} [Ops M] {n : Nat}

def domain (ρ : Fin 6 → M) (x : M) : Prop :=
  sat (ext x (ext (num 0) (ext (num 0) (ext (num 0)
    (fun i : Fin 5 => ρ i.succ))))) (Raw.well Signs.interior)

def frame := Signs.frameAt (slot 4) (slot 3) (N 0) (N 0)
def world := Signs.quotient frame Signs.interior

theorem atUnary (σ : Fin n → M) (f : Frame) (s : Form 9) (x : T) :
    sat σ (Signs.unary f s x n) ↔ sat (ext (val σ (x n)) (fun i => val σ (f i n))) s := by
  rw [Signs.unary,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun e => sat e s)
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

theorem atBinary (σ : Fin n → M) (f : Frame) (s : Form 10) (x y : T) :
    sat σ (Signs.binary f s x y n) ↔
      sat (ext (val σ (x n)) (ext (val σ (y n)) (fun i => val σ (f i n)))) s := by
  rw [Signs.binary,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun e => sat e s)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

variable [IsPA M]

def EmptySim (M : Type) [Ops M] : Prop :=
  ∀ (ρ : Fin 8 → M) (x y : M), ¬ sat (ext x (ext y ρ)) (Raw.sim Signs.interior)

theorem valueAt (σ : Fin n → M) (e j x : T)
    (he : ∀ v, val (ext v σ) (e (n+1)) = val σ (e n))
    (hj : ∀ v, val (ext v σ) (j (n+1)) = val σ (j n))
    (vz : ∀ v, val (ext v σ) (slot n (n+1)) = v) :
    sat σ (Signs.value e j x n) ↔ Value (val σ (e n)) (val σ (j n)) (val σ (x n)) := by
  change (¬ sat σ (Signs.get e j x n) →
    sat σ (.and (.neg (.ex (Signs.get e j (slot n) (n+1)))) (.eq (x n) (.num 1)))) ↔ _
  simp only [sat_and,sat,sat_ex,Signs.get,sat_read,he,hj,vz]
  constructor
  · intro h
    by_cases g : Gets (val σ (e n)) (val σ (j n)) (val σ (x n))
    · exact Or.inl g
    · exact Or.inr (h g)
  · rintro (g|g) h
    · exact (h g).elim
    · exact g

end LTF.LA34
