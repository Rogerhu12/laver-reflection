import LTF.UD1.IterSuccessor

/-! Bind the normalized histories at the exact names of B's graphs.
Only the two antecedents of the step are exchanged. At each of the
three exits both occurrences of the graph are converted, including
the arbitrary successful output in the uniqueness test. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Iteration
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open LTF.U1.Arithmetic (le addLaw mulLaw powLaw laws)

def operand (k : Kind) := all 139 (all 140
  (imp (conj (N 139) (N 140)) (transition k)))

private def swap (k : Kind) : Rule (operand k) (all 140 (imp (N 140) (premise k))) := by
  let Γ := [N 139,N 140,operand k]
  have l : Seq Γ (operand k) := Seq.top.weak.weak
  have t := l.spec.spec.mp (Seq.pair Seq.top Seq.top.weak)
  exact (Seq.gen 140 (Seq.gen 139 t.intro (fresh (by cases k <;> decide))).intro
    (fresh (by cases k <;> decide))).intro.proof

def addAt : Rule (normalized .add) addLaw :=
  Alpha.sound 160 _ _ (by decide)

def mulStep : Rule addLaw (operand .mul) :=
  Alpha.sound 160 _ _ (by decide)

def mulAt : Rule (normalized .mul) mulLaw :=
  Alpha.sound 160 _ _ (by decide)

def powStep : Rule mulLaw (operand .pow) :=
  Alpha.sound 160 _ _ (by decide)

def powAt : Rule (normalized .pow) powLaw :=
  Alpha.sound 160 _ _ (by decide)

def nextLaw (k : Kind) : Rule (operand k) (normalized k) :=
  cut (swap k) (normalizedLaw k)

end LTF.UD1.Iteration

namespace LTF.UD1
open LTF.C.Hilbert LTF.U1 Iteration
open LTF.U1.Arithmetic (addLaw mulLaw powLaw laws)

/-- D05. -/
def addition : Tree addLaw :=
  addAt.mp ((normalizedLaw .add).mp addPremise)

/-- D06. -/
def multiplication : Rule addLaw mulLaw :=
  cut mulStep (cut (nextLaw .mul) mulAt)

/-- D07. -/
def exponentiation : Rule mulLaw powLaw :=
  cut powStep (cut (nextLaw .pow) powAt)

def calculations : Tree laws := by
  have a : Seq [] addLaw := ⟨addition⟩
  have m : Seq [] mulLaw := ⟨multiplication.mp a.proof⟩
  have p : Seq [] powLaw := ⟨exponentiation.mp m.proof⟩
  exact (Seq.pair a (Seq.pair m p)).proof

example : Tree addLaw := addition
example : Rule addLaw mulLaw := multiplication
example : Rule mulLaw powLaw := exponentiation

#print axioms addition
#print axioms multiplication
#print axioms exponentiation
#print axioms calculations
end LTF.UD1
