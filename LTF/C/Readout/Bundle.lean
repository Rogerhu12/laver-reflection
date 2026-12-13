import LTF.C.FixedStages
import LTF.C.Readout.First
import LTF.C.Readout.RightOrbit
import LTF.C.Readout.Line

/-! The same 58 witnesses from Direct.enriched supply the graph and
common-column laws. No new scheme is introduced. -/
namespace LTF.C.Hilbert.Readout.Bundle
open Formula
open LTF

def graph := conj LeftGraph.laws (conj OrbitClosure.closed
  (conj RightPower.through (conj RightPower.transition RightOrbit.result)))
def column := conj Kernel.comparable (conj First.statement (conj Line.intersection Line.shift))
def facts := conj Reduction.data (conj graph column)
def output := Stage.bind facts 58

def openTree : Tree (imp Reduction.data facts) := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have g : Seq [Reduction.data] graph :=
    Seq.pair ((Seq.mp.liftTree LeftGraph.derive).mp h)
      (Seq.pair ((Seq.mp.liftTree OrbitClosure.derive).mp h)
        (Seq.pair ((Seq.mp.liftTree RightPower.prefixProof).mp h)
          (Seq.pair ((Seq.mp.liftTree RightPower.squareStep).mp h)
            ((Seq.mp.liftTree RightOrbit.derive).mp h))))
  have c : Seq [Reduction.data] column :=
    Seq.pair ((Seq.mp.liftTree Kernel.fromData).mp h)
      (Seq.pair ((Seq.mp.liftTree First.derive).mp h)
        (Seq.pair ((Seq.mp.liftTree Line.kernel).mp h)
          ((Seq.mp.liftTree Line.step).mp h)))
  exact (Seq.pair h (Seq.pair g c)).intro.proof

def derive : Tree (imp Direct.enriched output) := by
  let p := conj Reduction.data (conj Squares.formula NoCycles.two)
  have d : Seq [p] p := Seq.top
  exact Stage.liftBind ((Seq.mp.liftTree openTree).mp d.first).intro.proof 58

def tape : Checked (imp Direct.enriched output) := compile derive

theorem verified :
    B.Prf .zf (code derive) (toB (imp Direct.enriched output)).code = true :=
  checked derive

#check tape
#print axioms verified
end LTF.C.Hilbert.Readout.Bundle
