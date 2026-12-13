import LTF.UG2.Arity.RelSupply
import LTF.UG2.Fibres

/-! G14. Comparison at a sublevel. Adapted from the last three steps in
integration/UG1 at eba7b8f, LTF/UG1/Relativization.lean. Here the
ambient elementary map, its given image and the actual restriction are
open parameters. No original chain or particular restriction is used. -/
namespace LTF.UG2.Arity
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Junk (clearSlots)
set_option maxRecDepth 24576
set_option maxHeartbeats 24000000

def target := all 37 (imp (mem 37 91) (mem 37 85))
def evidence := conj original (conj inside (conj target
  (conj image (conj localMap (Tuple.maps 53 30 91)))))
def readings := all 100 (imp natural answer)

private def ctx := [small,ambient,succAt 100 70,natural,evidence]
private def compareAll : Seq ctx answer := by
  have s : Seq ctx small := Seq.top
  have a : Seq ctx ambient := Seq.top.weak
  have i : Seq ctx (succAt 100 70) := Seq.top.weak.weak
  have n : Seq ctx natural := Seq.top.weak.weak.weak
  have h : Seq ctx evidence := Seq.top.weak.weak.weak.weak
  have b : Seq ctx large := Seq.pair a.first (Seq.pair a.second.first a.second.second.first)
  have d : Seq ctx comparisonData := Seq.pair (Seq.pair h.second.first h.second.second.first)
    (Seq.pair n (Seq.pair i (Seq.pair s b)))
  have u := (Seq.mp.liftTree relativize).mp d
  have t : Seq ctx (Coordinate.total 86 84) := convert h.first.first.first.second (by decide)
  have e := h.second.second.second
  have c : Seq ctx control := Seq.pair i (Seq.pair h.second.first
    (Seq.pair e.first (Seq.pair t e.second)))
  have q := (Seq.mp.liftTree compareTuples).mp (Seq.pair c (Seq.pair u a.second.second.second))
  have g : Seq ctx raw := convert q (by decide +kernel)
  exact Seq.witness 101 (Seq.witness 102 (Seq.witness 103
    (Seq.pair s.first (Seq.pair s.second.first (Seq.pair s.second.second g)))))

private def atLength : Rule evidence (imp natural (imp (succAt 100 70) answer)) := by
  let Γ := [succAt 100 70,natural,evidence]
  have h : Seq Γ evidence := Seq.top.weak.weak
  have s := ((Seq.mp.liftTree (realize satisfaction)).mp h.first).mp Seq.top.weak
  have a := (((Seq.mp.liftTree supply).mp h.first).mp Seq.top.weak).mp Seq.top
  have x := Height.unpack [101,102,103] compareAll (by decide +kernel)
  have y := Height.unpack [71,72,73] x.intro (by decide +kernel)
  exact ((y.intro.mp a).mp s).intro.intro.intro.proof

def restrict : Rule evidence readings := by
  have h : Seq [evidence] evidence := Seq.top
  have k := ((Seq.mp.liftTree atLength).mp h).weak.mp Seq.top
  have e : Seq [natural,evidence] (ex 70 (succAt 100 70)) :=
    Alpha.convert ((Seq.mp.liftTree (.generalize 90 Fibres.successor)).inst 100
      (by decide)) (by decide)
  have z : Seq [natural,evidence] answer :=
    Seq.obtainEx e (k.weak.mp Seq.top) (clearSlots (by decide +kernel)) (by decide +kernel)
  exact (Seq.gen 100 z.intro (clearSlots (by decide +kernel))).intro.proof

end LTF.UG2.Arity