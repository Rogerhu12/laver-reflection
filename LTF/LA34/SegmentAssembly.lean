import LTF.LA34.SegmentRules

/-! Discharge the additional induction clause before returning to the
original reading context. The three origin sequents below are exactly
the non-inference fields of I4's SemanticSteps. -/
namespace LTF.LA34.Segments
open Laver.Arith (Form Proof raiseCtx Peano)
open LTF.A.Model
open LTF.Endpoint (r)
open LTF.I (consequence)
open LTF.I.Lines (valid)
open LTF.I.References

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

structure Origins : Prop where
  logical : Proof (segmentContext r) (.imp (I.Instruction.logical (.var 0)) (segmentValid r.truth))
  zf : Proof (segmentContext r) (.imp (I.Instruction.zf (.var 0)) (segmentValid r.truth))
  scheme : Proof (segmentContext r) (.imp (I.Instruction.scheme (.var 0)) (segmentValid r.truth))

theorem step (orig : Origins) :
    Proof (segmentContext r) (segmentValid r.truth) := by
  apply consequence
  intro M ops pa σ g
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  rw [satSegment]
  intro st q chk
  have h := B.HeadCheck.checkedHead (ext t (ext q Fin.elim0)) (.var 0) (.var 1) chk
  have tag := B.HeadCheck.realize (ext t ρ) h rfl
  change (¬ sat (ext t ρ) (I.Instruction.logical (.var 0))) →
    (¬ sat (ext t ρ) (I.Instruction.zf (.var 0))) →
    (¬ sat (ext t ρ) (I.Instruction.scheme (.var 0))) →
    (¬ sat (ext t ρ) (I.Instruction.mp (.var 0))) →
    sat (ext t ρ) (I.Instruction.gen (.var 0)) at tag
  have here : sat (ext t ρ) (segmentValid r.truth) := by
    by_cases l : sat (ext t ρ) (I.Instruction.logical (.var 0))
    · exact soundCtx orig.logical _ g l
    by_cases z : sat (ext t ρ) (I.Instruction.zf (.var 0))
    · exact soundCtx orig.zf _ g z
    by_cases s : sat (ext t ρ) (I.Instruction.scheme (.var 0))
    · exact soundCtx orig.scheme _ g s
    by_cases m : sat (ext t ρ) (I.Instruction.mp (.var 0))
    · exact soundCtx mpStep _ g m
    exact soundCtx genStep _ g (tag l z s m)
  exact (satSegment ρ t r.truth).mp here st q chk

/-- I4 eliminates the extra prior by PA induction. -/
theorem allLines (orig : Origins) :
    Proof r.plan.localCtx (.all (valid r.truth)) :=
  I.Lines.all_valid (segmentInduction r (step orig))

/-- Return to the original context. There is no rechecking obligation
for either of the physical concatenations. -/
theorem mpFromSegments (orig : Origins) : r.Apply := by
  apply consequence
  intro M ops pa σ g
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  have base : SatCtx (ext t ρ) (raiseCtx r.plan.localCtx) := fun _ h => g _ (.tail _ h)
  intro _
  exact soundCtx (allLines orig) ρ ((raise_iff t).mp base) t

#print axioms allLines
#print axioms mpFromSegments
end LTF.LA34.Segments
