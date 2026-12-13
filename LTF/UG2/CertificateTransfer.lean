import LTF.UG2.CertificateData

/-! G14. Transfer the four-parameter core and the trace on the very same
graph. In the reverse direction the two witnesses are quantified before
using the identity inclusion, so only three parameters remain. -/
namespace LTF.UG2.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (F D K V small i j)
open Relativize (rel)

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

def core (d v : Fin 140) (b g : Nat) := conj (level d v)
  (conj (ordinal b) (conj (covers d.val b g) (conj (cuts d.val g) (comparisons d.val g))))
def mainLow := core 116 117 small 119
def mainHigh := core 35 40 j K

private def mainTransferTest := PackNames.pack (mainLow) 116 117 small 119

def mainTransfer : Rule (elementaryAt 108 290) (imp mainPoints (imp (rel D mainLow) (rel 290 mainHigh))) := by
  let Γ := [mainPoints,elementaryAt 108 290]
  have m : Seq Γ (elementaryAt 108 290) := Seq.top.weak
  have t : Seq Γ mainPoints := Seq.top
  have a := PackNames.useFour mainTransferTest (by decide +kernel) (by decide +kernel)
  have b := (((a.inst 116 (by decide +kernel)).inst 117 (by decide +kernel)).inst
    small (by decide +kernel)).inst 119 (by decide +kernel)
  have c := (((b.inst i (by decide +kernel)).inst V (by decide +kernel)).inst
    j (by decide +kernel)).inst K (by decide +kernel)
  have d := ((c.inst 108 (by decide +kernel)).inst D (by decide +kernel)).inst 290 (by decide +kernel)
  have z := ((Seq.mp.liftTree d.proof).mp m).mp t
  have u : Seq Γ (imp (rel D mainLow) (rel 290 mainHigh)) :=
    PackNames.checked z.first (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def backTransfer : Rule (elementaryAt 92 91) (imp backPoints (imp (rel 91 hasSmall) (rel D hasSmall))) := by
  let Γ := [backPoints,elementaryAt 92 91]
  have m : Seq Γ (elementaryAt 92 91) := Seq.top.weak
  have t : Seq Γ backPoints := Seq.top
  have a := PackNames.useFour backTransferTest (by decide +kernel) (by decide +kernel)
  have b := (((a.inst 116 (by decide +kernel)).inst 117 (by decide +kernel)).inst
    118 (by decide +kernel)).inst 118 (by decide +kernel)
  have c := (((b.inst 116 (by decide +kernel)).inst 117 (by decide +kernel)).inst
    118 (by decide +kernel)).inst 118 (by decide +kernel)
  have d := ((c.inst 92 (by decide +kernel)).inst D (by decide +kernel)).inst 91 (by decide +kernel)
  have z := ((Seq.mp.liftTree d.proof).mp m).mp t
  have u : Seq Γ (imp (rel 91 hasSmall) (rel D hasSmall)) :=
    PackNames.checked z.second (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
