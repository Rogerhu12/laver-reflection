import LTF.UG3.G06
import LTF.C.Return

/-! Restriction to a set in the domain whose actual image is known.
    For arbitrary internal n, apply the G06 relativization at n+1 and
    trim the transported tuple only after choosing the full ambient
    comparison. No critical sequence is assumed of the column map. -/
namespace LTF.UG3.G06
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Narrow (fresh)
set_option maxRecDepth 16384

def range := all 37 (imp (mem 37 91) (mem 37 85))
def bounds := conj inside (conj range (conj image (conj localMap (Tuple.maps 53 30 91))))
def context := [small,ambient,succAt 100 70,natural,bounds,original]
def conclusion := all 100 (imp natural answer)

private def canonical : Rule localAgreement raw :=
  Alpha.sound 96 localAgreement raw (by decide +kernel)

private def total : Rule original (Coordinate.total 86 84) := by
  have h : Seq [original] original := Seq.top
  have a : Seq [original] (Coordinate.total 86 84) :=
    Alpha.convert h.first.first.second (by decide)
  exact a.intro.proof

private def compare (u : Inputs) : Seq context answer := by
  have a : Seq context small := Seq.top
  have b : Seq context ambient := Seq.top.weak
  have i : Seq context (succAt 100 70) := Seq.top.weak.weak
  have n : Seq context natural := Seq.top.weak.weak.weak
  have d : Seq context bounds := Seq.top.weak.weak.weak.weak
  have f : Seq context original := Seq.top.weak.weak.weak.weak.weak
  have t := (Seq.mp.liftTree total).mp f
  have l : Seq context large := Seq.pair b.first (Seq.pair b.second.first b.second.second.first)
  have m : Seq context comparisonData := Seq.pair (Seq.pair d.first d.second.first)
    (Seq.pair n (Seq.pair i (Seq.pair a l)))
  have c : Seq context control := Seq.pair i (Seq.pair d.first (Seq.pair d.second.second.first
    (Seq.pair t d.second.second.second)))
  have y := (Seq.mp.liftTree u.relativize).mp m
  have w := (Seq.mp.liftTree u.compareTuples).mp (Seq.pair c (Seq.pair y b.second.second.second))
  have z := (Seq.mp.liftTree canonical).mp w
  exact Seq.witness 101 (Seq.witness 102 (Seq.witness 103
    (Seq.pair a.first (Seq.pair a.second.first (Seq.pair a.second.second z)))))

def givenSuccessor (u : Inputs) :
    Rule original (imp bounds (imp natural (imp (succAt 100 70) answer))) := by
  let Γ := [succAt 100 70,natural,bounds,original]
  have n : Seq Γ natural := Seq.top.weak
  have f : Seq Γ original := Seq.top.weak.weak.weak
  have s := ((Seq.mp.liftTree u.realize).mp f).mp n
  have b := (((Seq.mp.liftTree u.supply).mp f).mp n).mp Seq.top
  have x := Height.unpack [101,102,103] (compare u) (by decide +kernel)
  have z := Height.unpack [71,72,73] x.intro (by decide +kernel)
  exact ((z.intro.mp b).mp s).intro.intro.intro.intro.proof

private def successor : Rule natural (ex 70 (succAt 100 70)) := by
  have d : Seq [] (imp (Statement.inductiveAtZero.change 0 100) (ex 5 (succAt 100 5))) :=
    (Seq.mp.liftTree (.generalize 0 Orbit.successorExists)).inst 100 (by decide)
  have t : Seq [] (imp natural (ex 70 (succAt 100 70))) := Alpha.convert d (by decide)
  exact t.proof

def restriction (u : Inputs) : Rule original (imp bounds conclusion) := by
  let Γ := [natural,bounds,original]
  have h : Seq Γ natural := Seq.top
  have k : Seq [succAt 100 70,natural,bounds,original] answer := ⟨givenSuccessor u⟩
  have p := Seq.obtainEx ((Seq.mp.liftTree successor).mp h) k
    (fresh (by decide +kernel)) (by decide +kernel)
  exact (Seq.gen 100 p.intro (fresh (by decide +kernel))).intro.intro.proof

end LTF.UG3.G06
