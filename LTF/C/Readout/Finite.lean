import LTF.C.Readout.Split
import LTF.C.Readout.FirstColumn
import LTF.C.Readout.Distrib
import LTF.C.Readout.Arithmetic

/-! Read the table at the very return index used in the paired traversal.
This is the coordinate graph, before encoding its digits. -/
namespace LTF.C.Hilbert.Readout.Finite
open LTF Formula

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def laws := conj Coordinates.laws (conj Coordinates.atUnit
  (conj Table.laws (conj FirstColumn.laws Distrib.laws)))

def localLaws : Tree (imp Reduction.data (imp Reduction.positive laws)) := by
  let Γ := [Reduction.positive,Reduction.data]
  have h : Seq Γ Reduction.data := Seq.top.weak
  have p : Seq Γ Reduction.positive := Seq.top
  have a := ((Seq.mp.liftTree Coordinates.derive).mp h).mp p
  have b := (Seq.mp.liftTree Coordinates.isZero).mp p
  have c := ((Seq.mp.liftTree Table.derive).mp h).mp p
  have d := ((Seq.mp.liftTree FirstColumn.derive).mp h).mp p
  have e := ((Seq.mp.liftTree Distrib.derive).mp h).mp p
  exact (Seq.pair a (Seq.pair b (Seq.pair c (Seq.pair d e)))).intro.intro.proof

def atReturn := laws.change 1 14

private def specialize : Tree (imp Reduction.data (imp (First.limit 14) atReturn)) := by
  have k : Seq [] (imp Reduction.data (imp (First.limit 14) atReturn)) :=
    (Seq.mp.liftTree (Tree.generalize 1 localLaws)).inst 14 (by decide)
  exact k.proof

def marked := conj Split.pair atReturn
def statement := ex 14 (ex 1 (ex 65 marked))

def derive : Tree (imp Reduction.data statement) := by
  have d : Seq [Reduction.data] Reduction.data := Seq.top
  have a := (Seq.mp.liftTree Split.derive).mp d
  have b := (Seq.mp.liftTree specialize).mp d
  have z : Seq [Reduction.data] statement := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    let Γ := [ex 1 (ex 65 Split.pair),Reduction.data]
    apply Seq.obtainEx (Seq.top : Seq Γ (ex 1 (ex 65 Split.pair))) _
      (fresh (by decide)) (by decide)
    let Δ := ex 65 Split.pair::Γ
    apply Seq.obtainEx (Seq.top : Seq Δ (ex 65 Split.pair)) _
      (fresh (by decide)) (by decide)
    have m : Seq (Split.pair::Δ) Split.pair := Seq.top
    have r := b.weak.weak.weak.mp m.first.first
    exact Seq.witness 14 (Seq.witness 1 (Seq.witness 65 (Seq.pair m r)))
  exact z.intro.proof

def openFacts := conj Reduction.data (conj RightOrbit.endpoint statement)
def output := Stage.bind openFacts 58

def ofEnriched : Tree (imp Direct.enriched output) := by
  let p := conj Reduction.data (conj Squares.formula NoCycles.two)
  have d : Seq [p] p := Seq.top
  have m := (Seq.mp.liftTree RightOrbit.last).mp d.first
  have t := (Seq.mp.liftTree derive).mp d.first
  exact Stage.liftBind (Seq.pair d.first (Seq.pair m t)).intro.proof 58

def tape : Checked (imp Direct.enriched output) := compile ofEnriched

theorem verified :
    B.Prf .zf (code ofEnriched) (toB (imp Direct.enriched output)).code = true :=
  checked ofEnriched

#check tape
#print axioms verified
#print axioms Arithmetic.addZero
#print axioms Arithmetic.mulZero
#print axioms Arithmetic.powZero
#print axioms Arithmetic.addLast
#print axioms Arithmetic.mulLast
#print axioms Arithmetic.powLast

end LTF.C.Hilbert.Readout.Finite
