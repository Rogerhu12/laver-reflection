import LTF.UG2.CertificateTransfer
import LTF.UG2.LowScope

/-! G14. The internal elementary graph compares the one fixed rank
test on both sides. Its two parameters occupy the first two slots of
a four-parameter test. The other two repeat the second argument. -/
namespace LTF.UG2.LowProof
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (valid)
open Height (D)
open Small (points elementaryAt level)
open Relativize (rel)
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000

private def packed := PackNames.pack (level 64 68) 64 68 68 68
private def entries := points 108 64 68 68 68 70 73 73 73

private def transfer : Rule (elementaryAt 108 107) (imp entries
    (imp (rel D (level 64 68)) (rel 107 (level 70 73)))) := by
  let Γ := [entries,elementaryAt 108 107]
  have m : Seq Γ (elementaryAt 108 107) := Seq.top.weak
  have t : Seq Γ entries := Seq.top
  have a := PackNames.useFour packed (by decide +kernel) (by decide +kernel)
  have b := (((a.inst 64 (by decide +kernel)).inst 68 (by decide +kernel)).inst
    68 (by decide +kernel)).inst 68 (by decide +kernel)
  have c := (((b.inst 70 (by decide +kernel)).inst 73 (by decide +kernel)).inst
    73 (by decide +kernel)).inst 73 (by decide +kernel)
  have d := ((c.inst 108 (by decide +kernel)).inst D (by decide +kernel)).inst 107
    (by decide +kernel)
  have z := ((Seq.mp.liftTree d.proof).mp m).mp t
  have u : Seq Γ (imp (rel D (level 64 68)) (rel 107 (level 70 73))) :=
    PackNames.cast z.first (by decide +kernel) (by decide +kernel) (by rfl)
  exact u.intro.intro.proof

def rankTransfer : Rule (valid 108 106) (imp positionsAtCut
    (imp (rel D (level 64 68)) (rel 107 (level 70 73)))) := by
  let Γ := [positionsAtCut,valid 108 106]
  have h : Seq Γ (valid 108 106) := Seq.top.weak
  have p : Seq Γ positionsAtCut := Seq.top
  have m : Seq Γ (elementaryAt 108 107) :=
    (Seq.mp.liftTree LowMap.lower).mp h.second.second.second.first
  have q := p.second.first
  have t : Seq Γ entries :=
    Seq.pair (Seq.pair p.first.first (Seq.pair p.first.second
      (Seq.pair p.first.second p.first.second)))
      (Seq.pair q.first (Seq.pair q.second (Seq.pair q.second q.second)))
  exact (((Seq.mp.liftTree transfer).mp m).mp t).intro.intro.proof

end LTF.UG2.LowProof