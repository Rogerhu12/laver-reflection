import LTF.LA34.Segments

/-! Use the actual host prior whenever the segment is also a suffix. -/
namespace LTF.LA34.Segments
open Laver.Arith (Proof Form Term Context)
open LTF.A.Model LTF.B LTF.B.HeadCheck LTF.B.Internal LTF.B.Internal.Replay
open LTF.F.Internal
open LTF.Endpoint (r)

set_option maxRecDepth 4096
set_option maxHeartbeats 300000
variable {M : Type} [Ops M]


variable [IsPA M]

/-- The host suffix clause still has priority. Only a detached
component needs the stronger induction hypothesis. -/
private theorem fromPriors (truth : Form 7) (Γ : Context 7) {ρ : Fin 6 → M} {t u c : M} (g : SatCtx (ext t ρ) (Code.below (segmentValid truth) :: Code.below (I.Lines.valid truth) :: Γ))
    (sm : lt u t) (st : Segment (ρ 3) u) (chk : Checked u c) :
    sat (ext c ρ) truth := by
  by_cases suf : sat (ext u ρ) I.Lines.suffix
  · have prev := (I.Lines.below_iff ρ t (I.Lines.valid truth)).mp
      (g _ (.tail _ (.head _))) u sm
    exact (I.sat_skip ρ u c truth).mp
      (prev suf c ((I.Lines.prf (ext c (ext u ρ)) (.var 1) (.var 0)).mpr chk))
  · have prev := (I.Lines.below_iff ρ t (segmentValid truth)).mp (g _ (.head _)) u sm
    exact (segmentAt ρ u truth).mp prev st c chk

theorem earlier {ρ : Fin 6 → M} {t u c : M} (g : SatCtx (ext t ρ) ctx)
    (sm : lt u t) (st : Segment (ρ 3) u) (chk : Checked u c) :
    sat (ext c ρ) r.truth :=
  fromPriors r.truth (Laver.Arith.raiseCtx r.plan.localCtx) g sm st chk

end LTF.LA34.Segments
