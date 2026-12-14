import LTF.EXPORT.SharedEnvironment
import LTF.EXPORT.SchemeBodyAlpha
import LTF.UD1.IterLaws
import LTF.UD1.AddOutput
import LTF.UD1.MulOutput
import LTF.UD1.PowerUnique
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


/-- Existence with a natural endpoint, without retaining the universal
comparison field of the original law. -/
def total (f : LTF.B.ArithGraph.Ternary) :=
  imp (conj (natural 0) (natural 1))
    (ex 2 (conj (natural 2) (graph f 2)))

private def forgetComparison (f : LTF.B.ArithGraph.Ternary) :
    Tree (imp (result f) (ex 2 (conj (natural 2) (graph f 2)))) := by
  have h : Seq [conj (natural 2) (conj (graph f 2)
      (all 3 (imp (graph f 3) (eq 2 3))))]
      (conj (natural 2) (conj (graph f 2)
        (all 3 (imp (graph f 3) (eq 2 3))))) := Seq.top
  exact Stage.liftEx 2 (Seq.pair h.first h.second.first).intro.proof

private def useTotal (f : LTF.B.ArithGraph.Ternary)
    (proof : Tree (law f)) : Tree (total f) := by
  have h : Seq [conj (natural 0) (natural 1)] (result f) :=
    (Seq.mp.liftTree proof).mp Seq.top
  exact ((Seq.mp.liftTree (forgetComparison f)).mp h).intro.proof

def additionTotal : Tree (total LTF.B.ArithGraph.addition) :=
  useTotal LTF.B.ArithGraph.addition addition

def multiplicationTotal : Tree (total LTF.B.ArithGraph.multiplication) :=
  useTotal LTF.B.ArithGraph.multiplication multiplication

def exponentiationTotal : Tree (total LTF.B.ArithGraph.exponentiation) :=
  useTotal LTF.B.ArithGraph.exponentiation exponentiation

private def originalUnique (f : LTF.B.ArithGraph.Ternary)
    (x y z w : Fin 160) :=
  imp (fromB (f x y z).body)
    (imp (fromB (f x y w).body) (eq z.val w.val))

private def originalUniqueClosed (f : LTF.B.ArithGraph.Ternary)
    (x y z w : Fin 160) :=
  all x.val (all y.val (all z.val (all w.val (originalUnique f x y z w))))

def unique (f : LTF.B.ArithGraph.Ternary) :=
  imp (graph f 2) (imp (graph f 3) (eq 2 3))

private def canonicalUniqueClosed (f : LTF.B.ArithGraph.Ternary) :=
  all 0 (all 1 (all 2 (all 3 (unique f))))

private def useUnique (f : LTF.B.ArithGraph.Ternary)
    (x y z w : Fin 160) (proof : Tree (originalUnique f x y z w))
    (names : Index.indices id (originalUniqueClosed f x y z w) =
      Index.indices id (canonicalUniqueClosed f)) : Tree (unique f) := by
  have allNames : Tree (originalUniqueClosed f x y z w) :=
    Tree.generalize x.val (Tree.generalize y.val
      (Tree.generalize z.val (Tree.generalize w.val proof)))
  have converted : Tree (canonicalUniqueClosed f) := (Index.sound names).mp allNames
  exact (show Seq [] (unique f) from
    (Seq.mp.liftTree converted).spec.spec.spec.spec).proof

private def additionOriginal :
    Tree (originalUnique LTF.B.ArithGraph.addition 151 152 153 154) := by
  have h : Seq [LTF.UD1.Radix.add 151 152 153] LTF.UD1.AddOutput.outputs :=
    Seq.mp.liftTree (LTF.UD1.AddOutput.derive.mp LTF.UD1.addition)
  exact (h.spec.spec.spec.spec.mp Seq.top).second.intro.proof

private def multiplicationOriginal :
    Tree (originalUnique LTF.B.ArithGraph.multiplication 151 152 153 154) := by
  have h : Seq [LTF.UD1.Radix.mul 151 152 153] LTF.UD1.MulOutput.outputs :=
    Seq.mp.liftTree (LTF.UD1.MulOutput.derive.mp
      (LTF.UD1.multiplication.mp LTF.UD1.addition))
  exact (h.spec.spec.spec.spec.mp Seq.top).second.intro.proof

private def exponentiationOriginal :
    Tree (originalUnique LTF.B.ArithGraph.exponentiation 140 141 144 145) :=
  LTF.UD1.Powers.outputs.mp
    (LTF.UD1.exponentiation.mp (LTF.UD1.multiplication.mp LTF.UD1.addition))

/-- Two successful readings at the same inputs agree. The original
output theorems obtain their input guards from the successful graph,
so no additional natural-number hypothesis is introduced here. -/
def additionUnique : Tree (unique LTF.B.ArithGraph.addition) :=
  useUnique LTF.B.ArithGraph.addition 151 152 153 154 additionOriginal
    (by decide +kernel)

def multiplicationUnique : Tree (unique LTF.B.ArithGraph.multiplication) :=
  useUnique LTF.B.ArithGraph.multiplication 151 152 153 154 multiplicationOriginal
    (by decide +kernel)

def exponentiationUnique : Tree (unique LTF.B.ArithGraph.exponentiation) :=
  useUnique LTF.B.ArithGraph.exponentiation 140 141 144 145 exponentiationOriginal
    (by decide +kernel)

#print axioms addition
#print axioms multiplication
#print axioms exponentiation
#print axioms additionNatural
#print axioms multiplicationNatural
#print axioms exponentiationNatural
#print axioms additionTotal
#print axioms multiplicationTotal
#print axioms exponentiationTotal
#print axioms additionUnique
#print axioms multiplicationUnique
#print axioms exponentiationUnique
end LTF.EXPORT.Shared.GraphLaws
