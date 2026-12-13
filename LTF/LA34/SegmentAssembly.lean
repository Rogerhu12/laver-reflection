import LTF.LA34.SegmentRules

/-! Discharge the additional induction clause before returning to the
original reading context. The three origin sequents below are exactly
the non-inference fields of I4's SemanticSteps. -/
namespace LTF.LA34.Segments
open Laver.Arith (Form Proof raiseCtx Peano)
open LTF.A.Model LTF.Endpoint (r)
open LTF.I (consequence)
open LTF.I.Lines (valid)
open LTF.F.Internal.Code (below)

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

structure Origins : Prop where
  logical : Proof ctx (.imp (I.Instruction.logical (.var 0)) (segmentValid r.truth))
  zf : Proof ctx (.imp (I.Instruction.zf (.var 0)) (segmentValid r.truth))
  scheme : Proof ctx (.imp (I.Instruction.scheme (.var 0)) (segmentValid r.truth))

theorem step (geo : Geometry) (refs : Proof [] Input.gen) (orig : Origins) :
    Proof ctx (segmentValid r.truth) := by
  apply consequence
  intro M ops pa σ g
  obtain ⟨ρ,t,rfl⟩ := split σ
  rw [segmentAt]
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
    · exact soundCtx (mpStep geo) _ g m
    exact soundCtx (genStep geo refs) _ g (tag l z s m)
  exact (segmentAt ρ t r.truth).mp here st q chk

private theorem plain {M : Type} [Ops M] [IsPA M] (geo : Geometry)
    (ρ : Fin 6 → M) (t : M) (h : sat (ext t ρ) (segmentValid r.truth)) :
    sat (ext t ρ) (valid r.truth) := by
  intro suf
  obtain ⟨k,hk⟩ := (sat_ex ..).mp suf
  have d : Drops (ρ 3) k t := (sat_suffix ..).mp hk
  exact h ((inTapeAt ρ t).mpr (geo.suffix d))

/-- The stronger prior entails the old one. Prove the former by the
PA induction axiom with this fixed formula and all its parameters. -/
theorem allLines (geo : Geometry) (refs : Proof [] Input.gen) (orig : Origins) :
    Proof r.plan.localCtx (.all (valid r.truth)) := by
  let P := segmentValid r.truth
  let Γ := r.plan.localCtx
  have nextLine : Proof (below P :: raiseCtx Γ) P := by
    apply consequence
    intro M ops pa σ g
    obtain ⟨ρ,t,rfl⟩ := split σ
    have prior := (I.Lines.below_iff ρ t P).mp (g _ (.head _))
    have old : sat (ext t ρ) (below (valid r.truth)) :=
      (I.Lines.below_iff ρ t _).mpr (fun u hu => plain geo ρ u (prior u hu))
    have base : SatCtx (ext t ρ) (raiseCtx Γ) := fun _ h => g _ (.tail _ h)
    exact soundCtx (step geo refs orig) _ ((base.cons old).cons (g _ (.head _)))
  have all : Proof Γ (.all (below P)) :=
    ((Proof.base (Peano.induction (below P))).mp (I.Lines.base Γ P)).mp
      (.gen (.intro ((I.Lines.append Γ P).mp nextLine)))
  apply I.Lines.all_valid
  apply consequence
  intro M ops pa ρ g t
  apply (I.Lines.below_iff ρ t _).mpr
  intro u hu
  exact plain geo ρ u ((I.Lines.below_iff ρ t P).mp (soundCtx all ρ g t) u hu)

/-- The result has the original prior, with no extra segment hypothesis
and no requirement to check a physically extended Horn certificate. -/
theorem mpFromSegments (geo : Geometry) (refs : Proof [] Input.gen) (orig : Origins) :
    r.Apply := by
  apply consequence
  intro M ops pa σ g
  obtain ⟨ρ,t,rfl⟩ := split σ
  have base : SatCtx (ext t ρ) (raiseCtx r.plan.localCtx) := fun _ h => g _ (.tail _ h)
  intro _
  exact soundCtx (allLines geo refs orig) ρ ((raise_iff t).mp base) t

#check (mpFromSegments : Geometry → Proof [] Input.gen → Origins →
  Proof r.context (.imp (I.Lines.table r.truth).mp (valid r.truth)))

#print axioms allLines
#print axioms mpFromSegments
end LTF.LA34.Segments
