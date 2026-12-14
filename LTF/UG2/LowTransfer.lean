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

private def packed := PackNames.pack (level 64 68) 64 68 68 68
private def entries := points 108 64 68 68 68 70 73 73 73

/- Split the finite syntax calculations so each is checked with the
   default heartbeat budget. -/
private def resultOf {Γ : List Formula} {p : Formula} (_ : Seq Γ p) := p

private theorem packedNames : AppliedFormula.allowedNames packed = true := by
  decide +kernel

private theorem packedFree : AppliedFormula.freeNames packed = true := by
  decide +kernel

private def transfer0 := PackNames.useFour packed packedNames packedFree

private def transfer1 := transfer0.inst 64 (by decide +kernel)

private def transfer2 := transfer1.inst 68 (by decide +kernel)

private def transfer3 := transfer2.inst 68 (by decide +kernel)

private def transfer4 := transfer3.inst 68 (by decide +kernel)

private def transfer5 := transfer4.inst 70 (by decide +kernel)

private def transfer6 := transfer5.inst 73 (by decide +kernel)

private def transfer7 := transfer6.inst 73 (by decide +kernel)

private def transfer8 := transfer7.inst 73 (by decide +kernel)

private def transfer9 := transfer8.inst 108 (by decide +kernel)

private def transfer10 := transfer9.inst D (by decide +kernel)

private def transfer11 := transfer10.inst 107 (by decide +kernel)

private def transferProjection :=
  let Γ := [entries,elementaryAt 108 107]
  let m : Seq Γ (elementaryAt 108 107) := Seq.top.weak
  let t : Seq Γ entries := Seq.top
  let z := ((Seq.mp.liftTree transfer11.proof).mp m).mp t
  z.first

private def transferTarget := imp (rel D (level 64 68)) (rel 107 (level 70 73))

private theorem transferSourceBound :
    (resultOf transferProjection).bound ≤ 1024 := by
  decide +kernel

private theorem transferTargetBound : transferTarget.bound ≤ 1024 := by
  decide +kernel

private theorem transferCanonical :
    Canonical.form id 1024 (resultOf transferProjection) =
      Canonical.form id 1024 transferTarget := by
  rfl

private def transfer : Rule (elementaryAt 108 107) (imp entries
    (imp (rel D (level 64 68)) (rel 107 (level 70 73)))) := by
  have u : Seq [entries,elementaryAt 108 107] transferTarget :=
    PackNames.cast transferProjection transferSourceBound transferTargetBound transferCanonical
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