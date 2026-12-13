import LTF.UG3.Receiver
import LTF.UG3.ImageTests

/-! Instance checks for the comparison of certificates. In reverse
    the two local witnesses are quantified. In the forward direction
    the six components use two overlapping four-coordinate tuples. -/
namespace LTF.UG3.Small
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open EntryCanon (query)
open Descent (edge)
open Height (D i V j F K small)
open Interpolation (condition opened)
open Relativize (rel)
set_option maxRecDepth 8192

open Arity (entries transmit dataOne dataTwo along includeName)

def diagonal := entries 92 116 117 118 116 116 117 118 116
def tupleOne := entries 108 116 37 119 116 35 36 39 35
def tupleTwo := entries 108 116 117 118 119 35 40 33 39
private def firstData := conj MapCells.renamed tupleOne
private def secondData := conj MapCells.renamed tupleTwo
private def test := ex small (ex 119 (certificate 31 32 small 119 33))

def pullLocal : Rule (conj includeName diagonal) (iff (localExists D) (localExists 91)) :=
  transmit (a := ex small (ex 119 low)) (b := ex small (ex 119 low))
    along (by decide) (by decide) test (by decide +kernel)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)

private def levelUp : Rule secondData
    (iff (rel D (Narrow.level 116 117)) (rel 107 (Narrow.level 35 40))) :=
  transmit (a := Narrow.level 116 117) (b := Narrow.level 35 40)
    dataTwo (by decide) (by decide) (Narrow.level 31 32) (by decide +kernel)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)

private def ordinalUp : Rule firstData
    (iff (rel D (RankHeight.ordinal small)) (rel 107 (RankHeight.ordinal j))) :=
  transmit (a := RankHeight.ordinal small) (b := RankHeight.ordinal j)
    dataOne (by decide) (by decide) (RankHeight.ordinal 32) (by decide +kernel)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)

private def coversUp : Rule firstData
    (iff (rel D (covers 116 small 119)) (rel 107 (covers i j K))) :=
  transmit (a := covers 116 small 119) (b := covers i j K)
    dataOne (by decide) (by decide) (covers 31 32 33) (by decide +kernel)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)

private def cutsUp : Rule firstData
    (iff (rel D (cuts 116 119)) (rel 107 (cuts i K))) :=
  transmit (a := cuts 116 119) (b := cuts i K)
    dataOne (by decide) (by decide) (cuts 31 33) (by decide +kernel)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)

private def comparisonsUp : Rule firstData
    (iff (rel D (comparisons 116 119)) (rel 107 (comparisons i K))) :=
  transmit (a := comparisons 116 119) (b := comparisons i K)
    dataOne (by decide) (by decide) (comparisons 31 33) (by decide +kernel)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)

private def traceUp : Rule secondData
    (iff (rel D (Height.describes 117 118 119)) (rel 107 (Height.describes V Height.B K))) :=
  transmit (a := Height.describes 117 118 119) (b := Height.describes V Height.B K)
    dataTwo (by decide) (by decide) (Height.describes 32 33 34) (by decide +kernel)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)

def pushLocal : Rule (conj MapCells.renamed (conj tupleOne tupleTwo))
    (imp (rel D low) (rel 107 high)) := by
  let a := conj MapCells.renamed (conj tupleOne tupleTwo)
  let Γ := [rel D low,a]
  have b : Seq Γ (rel D low) := Seq.top
  have d : Seq Γ a := Seq.top.weak
  have l : Seq Γ firstData := Seq.pair d.first d.second.first
  have r : Seq Γ secondData := Seq.pair d.first d.second.second
  have v := ((Seq.mp.liftTree levelUp).mp r).first.mp b.first
  have o := ((Seq.mp.liftTree ordinalUp).mp l).first.mp b.second.first
  have c := ((Seq.mp.liftTree coversUp).mp l).first.mp b.second.second.first
  have t := ((Seq.mp.liftTree cutsUp).mp l).first.mp b.second.second.second.first
  have k := ((Seq.mp.liftTree comparisonsUp).mp l).first.mp b.second.second.second.second.first
  have z := ((Seq.mp.liftTree traceUp).mp r).first.mp b.second.second.second.second.second
  have u : Seq Γ (rel 107 high) :=
    Seq.pair v (Seq.pair o (Seq.pair c (Seq.pair t (Seq.pair k z))))
  exact u.intro.intro.proof

end LTF.UG3.Small
