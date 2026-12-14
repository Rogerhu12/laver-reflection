import LTF.UG2.CertificateData

/-! G14. Transfer the four-parameter core and the trace on the very same
graph. In the reverse direction the two witnesses are quantified before
using the identity inclusion, so only three parameters remain. -/
namespace LTF.UG2.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (F D K V small i j)
open Relativize (rel)

set_option maxRecDepth 32768

def core (d v : Fin 140) (b g : Nat) := conj (level d v)
  (conj (ordinal b) (conj (covers d.val b g) (conj (cuts d.val g) (comparisons d.val g))))
def mainLow := core 116 117 small 119
def mainHigh := core 35 40 j K

/- Instantiation and canonical checks are separate declarations so each
   finite syntactic calculation is checked with the default heartbeat budget. -/
private def resultOf {Γ : List Formula} {p : Formula} (_ : Seq Γ p) := p

private def mainTransferTest := PackNames.pack (mainLow) 116 117 small 119

private theorem mainTransferNames : AppliedFormula.allowedNames mainTransferTest = true := by
  decide +kernel

private theorem mainTransferFree : AppliedFormula.freeNames mainTransferTest = true := by
  decide +kernel

private def mainTransfer0 :=
  PackNames.useFour mainTransferTest mainTransferNames mainTransferFree

private def mainTransfer1 := mainTransfer0.inst 116 (by decide +kernel)

private def mainTransfer2 := mainTransfer1.inst 117 (by decide +kernel)

private def mainTransfer3 := mainTransfer2.inst small (by decide +kernel)

private def mainTransfer4 := mainTransfer3.inst 119 (by decide +kernel)

private def mainTransfer5 := mainTransfer4.inst i (by decide +kernel)

private def mainTransfer6 := mainTransfer5.inst V (by decide +kernel)

private def mainTransfer7 := mainTransfer6.inst j (by decide +kernel)

private def mainTransfer8 := mainTransfer7.inst K (by decide +kernel)

private def mainTransfer9 := mainTransfer8.inst 108 (by decide +kernel)

private def mainTransfer10 := mainTransfer9.inst D (by decide +kernel)

private def mainTransfer11 := mainTransfer10.inst 290 (by decide +kernel)

private def mainTransferProjection :=
  let Γ := [mainPoints,elementaryAt 108 290]
  let m : Seq Γ (elementaryAt 108 290) := Seq.top.weak
  let t : Seq Γ mainPoints := Seq.top
  let z := ((Seq.mp.liftTree mainTransfer11.proof).mp m).mp t
  z.first

private def mainTransferTarget := imp (rel D mainLow) (rel 290 mainHigh)

private theorem mainTransferSourceBound :
    (resultOf mainTransferProjection).bound ≤ 1024 := by
  decide +kernel

private theorem mainTransferTargetBound :
    mainTransferTarget.bound ≤ 1024 := by
  decide +kernel

private theorem mainTransferCanonical :
    Canonical.check 1024 (resultOf mainTransferProjection) mainTransferTarget = true := by
  decide +kernel

def mainTransfer : Rule (elementaryAt 108 290) (imp mainPoints (imp (rel D mainLow) (rel 290 mainHigh))) := by
  have u : Seq [mainPoints,elementaryAt 108 290] mainTransferTarget :=
    PackNames.checked mainTransferProjection mainTransferSourceBound
      mainTransferTargetBound mainTransferCanonical
  exact u.intro.intro.proof

private def lastTransferTest := PackNames.pack (Height.describes 117 118 119) 117 118 119 119

def lastTransfer : Rule (elementaryAt 108 290) (imp lastPoints (imp (rel D (Height.describes 117 118 119)) (rel 290 (Height.describes V Height.B K)))) := by
  let Γ := [lastPoints,elementaryAt 108 290]
  have m : Seq Γ (elementaryAt 108 290) := Seq.top.weak
  have t : Seq Γ lastPoints := Seq.top
  have a := PackNames.useFour lastTransferTest (by decide +kernel) (by decide +kernel)
  have b := (((a.inst 117 (by decide +kernel)).inst 118 (by decide +kernel)).inst
    119 (by decide +kernel)).inst 119 (by decide +kernel)
  have c := (((b.inst V (by decide +kernel)).inst Height.B (by decide +kernel)).inst
    K (by decide +kernel)).inst K (by decide +kernel)
  have d := ((c.inst 108 (by decide +kernel)).inst D (by decide +kernel)).inst 290 (by decide +kernel)
  have z := ((Seq.mp.liftTree d.proof).mp m).mp t
  have u : Seq Γ (imp (rel D (Height.describes 117 118 119)) (rel 290 (Height.describes V Height.B K))) :=
    PackNames.checked z.first (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact u.intro.intro.proof

private def backTransferTest := PackNames.pack (hasSmall) 116 117 118 118

private theorem backTransferNames : AppliedFormula.allowedNames backTransferTest = true := by
  decide +kernel

private theorem backTransferFree : AppliedFormula.freeNames backTransferTest = true := by
  decide +kernel

private def backTransfer0 :=
  PackNames.useFour backTransferTest backTransferNames backTransferFree

private def backTransfer1 := backTransfer0.inst 116 (by decide +kernel)

private def backTransfer2 := backTransfer1.inst 117 (by decide +kernel)

private def backTransfer3 := backTransfer2.inst 118 (by decide +kernel)

private def backTransfer4 := backTransfer3.inst 118 (by decide +kernel)

private def backTransfer5 := backTransfer4.inst 116 (by decide +kernel)

private def backTransfer6 := backTransfer5.inst 117 (by decide +kernel)

private def backTransfer7 := backTransfer6.inst 118 (by decide +kernel)

private def backTransfer8 := backTransfer7.inst 118 (by decide +kernel)

private def backTransfer9 := backTransfer8.inst 92 (by decide +kernel)

private def backTransfer10 := backTransfer9.inst D (by decide +kernel)

private def backTransfer11 := backTransfer10.inst 91 (by decide +kernel)

private def backTransferProjection :=
  let Γ := [backPoints,elementaryAt 92 91]
  let m : Seq Γ (elementaryAt 92 91) := Seq.top.weak
  let t : Seq Γ backPoints := Seq.top
  let z := ((Seq.mp.liftTree backTransfer11.proof).mp m).mp t
  z.second

private def backTransferTarget := imp (rel 91 hasSmall) (rel D hasSmall)

private theorem backTransferSourceBound :
    (resultOf backTransferProjection).bound ≤ 1024 := by
  decide +kernel

private theorem backTransferTargetBound :
    backTransferTarget.bound ≤ 1024 := by
  decide +kernel

private theorem backTransferCanonical :
    Canonical.check 1024 (resultOf backTransferProjection) backTransferTarget = true := by
  decide +kernel

def backTransfer : Rule (elementaryAt 92 91) (imp backPoints (imp (rel 91 hasSmall) (rel D hasSmall))) := by
  have u : Seq [backPoints,elementaryAt 92 91] backTransferTarget :=
    PackNames.checked backTransferProjection backTransferSourceBound
      backTransferTargetBound backTransferCanonical
  exact u.intro.intro.proof

def reflects : Rule frame (imp inputs (imp (rel 91 hasSmall) (rel D hasSmall))) := by
  have t : Seq [inputs,frame] frame := Seq.top.weak
  have a := (Seq.mp.liftTree backwards).mp t
  have v := ((Seq.mp.liftTree identityPoints).mp t).mp Seq.top
  exact (((Seq.mp.liftTree backTransfer).mp a).mp v).intro.intro.proof

def relative : Rule actual (imp locations (imp observations
    (imp (rel D low) (rel 290 high)))) := by
  let Γ := [rel D low,observations,locations,actual]
  have h : Seq Γ actual := Seq.top.weak.weak.weak
  have p : Seq Γ (rel D low) := Seq.top
  have a := (Seq.mp.liftTree forwards).mp h
  have b := (((Seq.mp.liftTree observed).mp h).mp Seq.top.weak.weak).mp Seq.top.weak
  have x := p.second.second.second
  have y : Seq Γ (rel D mainLow) := Seq.pair p.first (Seq.pair p.second.first
    (Seq.pair p.second.second.first (Seq.pair x.first x.second.first)))
  have z := (((Seq.mp.liftTree mainTransfer).mp a).mp b.first).mp y
  have w := (((Seq.mp.liftTree lastTransfer).mp a).mp b.second).mp x.second.second
  have t := z.second.second.second
  have u : Seq Γ (rel 290 high) := Seq.pair z.first (Seq.pair z.second.first
    (Seq.pair z.second.second.first (Seq.pair t.first (Seq.pair t.second w))))
  exact u.intro.intro.intro.intro.proof

end LTF.UG2.Small
