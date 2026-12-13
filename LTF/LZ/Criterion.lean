import LTF.LZ.Horn
import LTF.LZ.Open
import LTF.LZ.Literal

/-! Characterization at the exact H5 consumer. For the three negative
signs the necessary and sufficient condition is that the corresponding
literal cannot occur in the checked, active suffix context. -/
namespace LTF.LZ
open Laver.Arith
open LTF.A.Model
open LTF.L1.ZFStep
open LTF.Endpoint (r)
open LTF.I.Lines
open LTF.F.Internal (skip)
open LTF.B.Raw.ZACode

set_option maxRecDepth 4096

theorem checkedAt (s : Reading) : Proof (frame s) checked :=
  trace s (scan s) (horn s)

theorem current {r : Reading} (h : r.ZF) : Proof (frame r) (skip r.truth) := by
  unfold Reading.ZF at h
  have hv : Proof ((table r.truth).zf :: r.context) (valid r.truth) :=
    (h.more _).mp (.here _ _)
  have hx : Proof (suffix :: (table r.truth).zf :: r.context)
      (.all (.imp (B.prfAt (.var 1) (.var 0)) (skip r.truth))) :=
    (hv.more _).mp (.here _ _)
  exact (hx.fresh.more _).mp (.here _ _)

/-- No new condition is imposed on the tape. This predicate tests for
the indicated actual pair of codes under the original frame. -/
def occurrence (z : B.ZAx) : Form 8 := .ex (.and src (literal z))

def absent (z : B.ZAx) : Prop := Proof (frame r) (.neg (occurrence z))

private theorem excludes (h : r.ZF) (z : B.ZAx)
    (bad : Proof (CaseCtx z) (.neg (skip r.truth).lift)) : absent z := by
  unfold absent
  apply I.consequence
  intro M _ _ σ ctx hit
  obtain ⟨o,ho⟩ := (sat_ex ..).mp hit
  obtain ⟨hs,hl⟩ := (sat_and ..).mp ho
  have full : SatCtx (ext o σ) (CaseCtx z) :=
    (((raise_iff o).mpr ctx).cons hs).cons hl
  exact soundCtx bad _ full ((sat_lift ..).mpr (soundCtx (current h) σ ctx))

theorem signObstruction (z : B.ZAx) (h : flag z.form = false) :
    LiteralCase r z ↔ absent z := by
  constructor
  · intro pos
    unfold absent
    apply I.consequence
    intro M _ _ σ ctx hit
    obtain ⟨o,ho⟩ := (sat_ex ..).mp hit
    obtain ⟨hs,hl⟩ := (sat_and ..).mp ho
    have full : SatCtx (ext o σ) (CaseCtx z) :=
      (((raise_iff o).mpr ctx).cons hs).cons hl
    exact soundCtx (literalNo z h) _ full (soundCtx pos _ full)
  · intro none
    unfold LiteralCase
    apply I.consequence
    intro M _ _ σ ctx
    let ρ : Fin 8 → M := fun i => σ i.succ
    have η : ext (σ 0) ρ = σ := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    have rest : SatCtx σ (raiseCtx (frame r)) := fun _ hm => ctx _ (.tail _ (.tail _ hm))
    have lift : SatCtx (ext (σ 0) ρ) (raiseCtx (frame r)) := by rw [η]; exact rest
    have g : SatCtx ρ (frame r) := (raise_iff (σ 0)).mp lift
    apply False.elim
    apply soundCtx none ρ g
    apply (sat_ex ..).mpr
    refine ⟨σ 0,?_⟩
    rw [η,sat_and]
    exact ⟨ctx _ (.tail _ (.head _)),ctx _ (.head _)⟩

/-- Both directions use the same checked frame. In particular no
unrestricted semantic failure is taken to refute a contextual proof. -/
theorem exactCriterion :
    r.ZF ↔ absent .ext ∧ absent .power ∧ absent .infinity := by
  constructor
  · intro h
    exact ⟨excludes h .ext notExt,excludes h .power notPower,excludes h .infinity notInfinity⟩
  · rintro ⟨he,hp,hi⟩
    exact L1.ZFStep.zf r {
      scan := scan r
      horn := horn r
      extensional := (signObstruction .ext rfl).mpr he
      emptySet := emptySet
      pairing := pairing
      unionSet := unionSet
      powers := (signObstruction .power rfl).mpr hp
      infinity := (signObstruction .infinity rfl).mpr hi
      foundation := foundation
      separation := separation
      closeSep := closeSep
      replacement := replacement
      closeRepl := closeRepl }


#print axioms exactCriterion
end LTF.LZ
