import LTF.LT3.Collapse
import LTF.Endpoint.Remaining

/-! T29 on the H5 reading. The antecedent already fails before
a proof suffix or a sign diagram is opened. We expose this fact as
a separate PA theorem to prevent mistaking this sequent for a
satisfaction theorem about a realizable upper world. -/
namespace LTF.LT3
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.Endpoint (r q a)
open LTF.D.Internal.Supply (hide)
open LTF.I.Lines (Reading)

set_option maxRecDepth 4096

theorem rejectBody : Proof [] (.neg (hide 8 6 (Top.body a))) := by
  apply I.consequence
  intro N _ _ ρ _ h
  simp only [hide,sat_ex] at h
  obtain ⟨k,l,t,v,w,e,body⟩ := h
  let σ := ext e (ext w (ext v (ext t (ext l (ext k ρ)))))
  have d : Proof [Top.body a] (Top.ordered a) :=
    (Proof.here (Top.body a) []).snd.snd.snd.snd.snd.snd.snd.fst
  have ctx : SatCtx σ [] := by simp [SatCtx]
  exact sound noOrder σ (soundCtx d σ (ctx.cons body))

/-- The exact selected-context sequent, with no decoding hypothesis. -/
theorem t29 : Proof r.selected (.imp (.and Clock.visit (hide 8 6 (Top.body a)))
    (r.level.inst Reading.height)) := by
  apply I.consequence
  intro N _ _ ρ _ h
  exact (sound rejectBody ρ ((sat_and ..).mp h).2).elim

/-- This checks precisely the consequence of *any* attempt to supply
T28. It does not assert that the represented context is inconsistent. -/
theorem obstruction {Γ : Context 8} (h : Proof Γ (hide 8 6 (Top.body a))) :
    Proof Γ (.neg (.eq (.num 0) (.num 0))) := by
  apply I.consequence
  intro N _ _ ρ ctx
  exact (sound rejectBody ρ (soundCtx h ρ ctx)).elim

end LTF.LT3
