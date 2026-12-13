import LTF.LA34.SegmentAssembly
import LTF.LA34.FixedTruth
import LTF.LA34.Inputs
import LTF.Endpoint.Remaining

/-! For the direct proof the only external inputs are the two syntactic
reference inversions.
They refer to the original suffix of d and to the conclusion currently
being checked. The syntax table for the shared premise
is derived locally from the same checked proof. -/
namespace LTF.LA34
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.I.Lines (suffix valid table)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {M : Type} [Ops M]

abbrev MPReferences := Proof [] Input.mp
abbrev GenReferences := Proof [] Input.gen

variable [IsPA M]

private theorem atSuffix (ρ : Fin 6 → M) (u : M) :
    sat (ext u ρ) suffix ↔ ∃ j, Drops (ρ 3) j u := by
  simp only [suffix,sat_ex,sat_suffix]
  <;> rfl

/-- Instantiate the prior at u, not at the offset j. Supply the actual
suffix witness and the checked conclusion before removing the tape slot. -/
theorem priorAt (ρ : Fin 6 → M) (t c : M)
    (prior : sat (ext t ρ) (F.Internal.Code.below (valid r.truth)))
    (ref : Earlier (ρ 3) t c) : ValidAt (domain ρ) c := by
  obtain ⟨u,j,drop,small,check⟩ := ref
  have previous := (I.Lines.below_iff ρ t (valid r.truth)).mp prior u small
  have hp : sat (ext c (ext u ρ)) (B.prfAt (.var 1) (.var 0)) :=
    (I.Lines.prf _ _ _).mpr check
  have truth := (I.sat_skip ρ u c r.truth).mp
    (previous ((atSuffix ρ u).mpr ⟨j,drop⟩) c hp)
  exact (truthAt ρ c).mp truth

private theorem splitEnv (σ : Fin 7 → M) :
    σ = ext (σ 0) (fun i : Fin 6 => σ i.succ) := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- A03. The two prior instantiations share the same premise and
environment. No choice of a preferred conclusion of t is made. -/
theorem mp (refs : MPReferences) : r.Apply := by
  apply I.consequence
  intro N ops pa σ ctx
  let ρ : Fin 6 → N := fun i => σ i.succ
  let t := σ 0
  have prior : sat σ (F.Internal.Code.below (valid r.truth)) := ctx _ (.head _)
  rw [splitEnv σ] at prior ⊢
  intro active _ c proof
  obtain ⟨a,left,right⟩ := mpAt refs ρ t c active proof
  apply (I.sat_skip ρ t c r.truth).mpr
  apply (truthAt ρ c).mpr
  exact applyAt (defaultIn ρ) left.formed (priorAt ρ t a prior left)
    (priorAt ρ t (binaryCode 3 a c) prior right)

/-- A04. The binder comes from this very instruction. The new masks
realize the premise at each demanded update of each legal assignment. -/
theorem gen (refs : GenReferences) : r.Generalize := by
  apply I.consequence
  intro N ops pa σ ctx
  let ρ : Fin 6 → N := fun i => σ i.succ
  let t := σ 0
  have prior : sat σ (F.Internal.Code.below (valid r.truth)) := ctx _ (.head _)
  rw [splitEnv σ] at prior ⊢
  intro active _ c proof
  obtain ⟨i,a,eq,ref⟩ := genAt refs ρ t c active proof
  apply (I.sat_skip ρ t c r.truth).mpr
  apply (truthAt ρ c).mpr
  rw [eq]
  exact universal i (defaultIn ρ) (priorAt ρ t a prior ref)

example : r = F.Joint.Decode.reading candidate test Signs.truth Signs.level := rfl
example : q = E.Coded.restriction := rfl
example : a.sim = Raw.sim edge := rfl

#check (Remaining.mp : Remaining → Proof r.context
  (.imp (table r.truth).mp (valid r.truth)))
#check (Remaining.gen : Remaining → Proof r.context
  (.imp (table r.truth).gen (valid r.truth)))
#check (mp : MPReferences → Proof r.context
  (.imp (table r.truth).mp (valid r.truth)))
#check (gen : GenReferences → Proof r.context
  (.imp (table r.truth).gen (valid r.truth)))

#check (Segments.mpFromSegments : Segments.Geometry → GenReferences → Segments.Origins →
  Proof r.context (.imp (table r.truth).mp (valid r.truth)))

example (m : MPReferences) (g : GenReferences) (logic : r.Logical) (zf : r.ZF)
    (top : Proof r.selected (r.level.inst I.Lines.Reading.height))
    (down : r.Back) (base : r.Base) (rd : r.Read) : r.plan.Matrix :=
  r.readMatrix B.classify logic zf top down base (mp m) (gen g) rd

#print axioms priorAt
#print axioms mp
#print axioms gen
end LTF.LA34
