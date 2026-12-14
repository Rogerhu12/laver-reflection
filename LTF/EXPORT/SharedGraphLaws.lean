import LTF.EXPORT.SharedEnvironment
import LTF.EXPORT.SchemeBodyAlpha
import LTF.UD1.IterLaws
import LTF.C.Readout.Arithmetic

/-! Closed ZF laws for the exact B arithmetic graphs at four canonical
names. Every natural-number guard is the capture-avoiding image of the
original unary formula, including guards inside the compared graphs. -/
namespace LTF.EXPORT.Shared.GraphLaws
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.EXPORT.SchemeBody

abbrev natural := Environment.natural

def graph (f : LTF.B.ArithGraph.Ternary) (z : Fin 4) :=
  fromB (f (0 : Fin 4) 1 z).body

def result (f : LTF.B.ArithGraph.Ternary) :=
  ex 2 (conj (natural 2) (conj (graph f 2)
    (all 3 (imp (graph f 3) (eq 2 3)))))

def law (f : LTF.B.ArithGraph.Ternary) :=
  imp (conj (natural 0) (natural 1)) (result f)

private def closed (f : LTF.B.ArithGraph.Ternary) := all 0 (all 1 (law f))

private def useLaw (f : LTF.B.ArithGraph.Ternary)
    (proof : Tree (LTF.U1.Arithmetic.graphLaw f))
    (names : Index.indices id (LTF.U1.Arithmetic.graphLaw f) =
      Index.indices id (closed f)) : Tree (law f) := by
  have converted : Tree (closed f) := (Index.sound names).mp proof
  exact (show Seq [] (law f) from (Seq.mp.liftTree converted).spec.spec).proof

def addition : Tree (law LTF.B.ArithGraph.addition) :=
  useLaw LTF.B.ArithGraph.addition LTF.UD1.addition (by decide +kernel)

def multiplication : Tree (law LTF.B.ArithGraph.multiplication) :=
  useLaw LTF.B.ArithGraph.multiplication
    (LTF.UD1.multiplication.mp LTF.UD1.addition) (by decide +kernel)

def exponentiation : Tree (law LTF.B.ArithGraph.exponentiation) :=
  useLaw LTF.B.ArithGraph.exponentiation
    (LTF.UD1.exponentiation.mp (LTF.UD1.multiplication.mp LTF.UD1.addition))
    (by decide +kernel)

private def originalOutput (f : LTF.B.ArithGraph.Ternary) :=
  imp (fromB (f (20 : Fin 23) 21 22).body)
    (Readout.Arithmetic.natAt 22)

private def canonicalOutput (f : LTF.B.ArithGraph.Ternary) :=
  imp (graph f 2) (natural 2)

private def originalOutputClosed (f : LTF.B.ArithGraph.Ternary) :=
  all 20 (all 21 (all 22 (originalOutput f)))

private def canonicalOutputClosed (f : LTF.B.ArithGraph.Ternary) :=
  all 0 (all 1 (all 2 (canonicalOutput f)))

private def useOutput (f : LTF.B.ArithGraph.Ternary)
    (proof : Tree (originalOutput f))
    (names : Index.indices id (originalOutputClosed f) =
      Index.indices id (canonicalOutputClosed f)) : Tree (canonicalOutput f) := by
  have allNames : Tree (originalOutputClosed f) :=
    Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 proof))
  have converted : Tree (canonicalOutputClosed f) := (Index.sound names).mp allNames
  exact (show Seq [] (canonicalOutput f) from
    (Seq.mp.liftTree converted).spec.spec.spec).proof

/-- A successful graph has a natural endpoint by its own last entry.
These three consequences need no extra input guards or existence law. -/
def additionNatural :
    Tree (imp (graph LTF.B.ArithGraph.addition 2) (natural 2)) :=
  useOutput LTF.B.ArithGraph.addition Readout.Arithmetic.addNat (by decide +kernel)

def multiplicationNatural :
    Tree (imp (graph LTF.B.ArithGraph.multiplication 2) (natural 2)) :=
  useOutput LTF.B.ArithGraph.multiplication Readout.Arithmetic.mulNat (by decide +kernel)

def exponentiationNatural :
    Tree (imp (graph LTF.B.ArithGraph.exponentiation 2) (natural 2)) :=
  useOutput LTF.B.ArithGraph.exponentiation Readout.Arithmetic.powNat (by decide +kernel)

#print axioms addition
#print axioms multiplication
#print axioms exponentiation
#print axioms additionNatural
#print axioms multiplicationNatural
#print axioms exponentiationNatural
end LTF.EXPORT.Shared.GraphLaws
