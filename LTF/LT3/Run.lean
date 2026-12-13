import LTF.LT3.Templates
import LTF.LT3.Digits

/-! The two non-realizable projections and the joint T20–T27 cut. -/
namespace LTF.LT3
open Laver.Arith LTF.A.Model LTF.L1
open LTF.Endpoint (a)
open LTF.D.Internal.Supply (hide)
open LTF.A.Outer (wk)

set_option maxRecDepth 4096
variable {Δ : Context 14}

/-- The two positive projections below have no joint model, even
separately. The T10 input allowed by the blueprint already entails
a graph entry in the same empty membership relation. -/
private theorem fromSource (rank : Proof Δ (Top.sourceRank a)) (p : Form 18) :
    Proof (omegaCtx Δ) p := by
  have bad : Proof Δ (.neg (.eq (.num 0) (.num 0))) := by
    apply I.consequence
    intro M _ _ ρ ctx
    exact (sound noSource ρ (soundCtx rank ρ ctx)).elim
  have deny : Proof (omegaCtx Δ) (.neg (.eq (.num 0) (.num 0))) :=
    (wk (wk (wk (wk bad)))).more trace
  exact .reductio (q := .eq (.num 0) (.num 0)) (.refl _) (deny.more _)

theorem t25 (rank : Proof Δ (Top.sourceRank a)) :
    Proof (omegaCtx Δ) (Top.initialEntry a) := fromSource rank _

theorem t26 (rank : Proof Δ (Top.sourceRank a)) :
    Proof (omegaCtx Δ) (Top.moved a) := fromSource rank _

theorem critical (history : Proof Δ (Top.name a)) (rank : Proof Δ (Top.sourceRank a)) :
    Top.RunProof a Δ :=
  ⟨trace,t20 history,t21,t22,t23,t24,t25 rank,t26 rank,t27⟩

/-- A genuine interpretation of this run is impossible, regardless
of how one chooses the trace or attempts to establish T25. -/
theorem rejectRun : Proof [] (.neg (hide 14 4 (Top.run a))) := by
  apply I.consequence
  intro M _ _ ρ _ h
  simp only [hide,sat_ex] at h
  obtain ⟨d,f,z,x,run⟩ := h
  let σ := ext x (ext z (ext f (ext d ρ)))
  have ctx : SatCtx σ [] := by simp [SatCtx]
  have first : Proof [Top.run a] (Top.initialEntry a) :=
    (Proof.here (Top.run a) []).snd.snd.snd.snd.fst
  exact sound noEntry σ (soundCtx first σ (ctx.cons run))

/-- The choice of trace cannot remove the obstruction. -/
theorem runIff : Top.RunProof a Δ ↔ Proof Δ (.neg (.eq (.num 0) (.num 0))) := by
  constructor
  · intro h
    apply I.consequence
    intro M _ _ ρ ctx
    exact (sound rejectRun ρ (soundCtx (Top.criticalPart a h) ρ ctx)).elim
  · intro bad
    have derive (p : Form 14) : Proof Δ p :=
      .reductio (q := .eq (.num 0) (.num 0)) (.refl _) (bad.more _)
    exact critical (derive _) (derive _)

end LTF.LT3
