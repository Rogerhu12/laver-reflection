import LTF.UD1.IterSuccessor
import LTF.UD1.IterScale
import LTF.UD1.Scale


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


open LTF.UD1.IterScale (same paired pieces under backward)

private def identical {p q : Formula} (h : p = q) : Rule p q := by
  rw [h]
  exact same

private def contra {a b c : Formula} (d : Rule a b) : Rule (imp b c) (imp a c) := by
  have h : Seq [a,imp b c] a := Seq.top
  exact (Seq.top.weak.mp ((Seq.mp.liftTree d).mp h)).intro.intro.proof

private def uniqueMap {p q a b : Formula} (d : Rule p a) (e : Rule b q) :
    Rule (uniqueAt p q) (uniqueAt a b) :=
  Stage.liftEx 142 (paired same (paired d (underAll 143 (contra e))))

def addForward : Rule (graph .add 141 142)
    (OpenB.read (B.ArithGraph.addition (140 : Fin 160) 141 142)) := by
  apply paired same
  apply paired same
  apply Stage.liftEx 160
  apply pieces
  · exact same
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact same
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact same
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact identical (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def addReverse : Rule (OpenB.read (B.ArithGraph.addition (140 : Fin 160) 141 143))
    (graph .add 141 143) := by
  apply paired same
  apply paired same
  apply Stage.liftEx 160
  apply pieces
  · exact same
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact identical (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def addAt : Rule (normalized .add) addLaw :=
  underAll 140 (underAll 141 (underImp _ (uniqueMap addForward addReverse)))

def mulForward : Rule (graph .mul 141 142)
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)) := by
  apply paired same
  apply paired same
  apply Stage.liftEx 160
  apply pieces
  · exact same
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact same
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact same
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact identical (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def mulReverse : Rule (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 143))
    (graph .mul 141 143) := by
  apply paired same
  apply paired same
  apply Stage.liftEx 160
  apply pieces
  · exact same
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact identical (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def mulAt : Rule (normalized .mul) mulLaw :=
  underAll 140 (underAll 141 (underImp _ (uniqueMap mulForward mulReverse)))

def powForward : Rule (graph .pow 141 142)
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 160) 141 142)) := by
  apply paired same
  apply paired same
  apply Stage.liftEx 160
  apply pieces
  · exact same
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact same
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact same
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact identical (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def powReverse : Rule (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 160) 141 143))
    (graph .pow 141 143) := by
  apply paired same
  apply paired same
  apply Stage.liftEx 160
  apply pieces
  · exact same
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact identical (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def powAt : Rule (normalized .pow) powLaw :=
  underAll 140 (underAll 141 (underImp _ (uniqueMap powForward powReverse)))


private def swapArguments {p q : Formula}
    (u : (all 141 p).allowed 140 139 = true)
    (v : (p.change 140 139).allowed 141 140 = true)
    (e : (p.change 140 139).change 141 140 = q)
    (f : (all 140 (all 141 p)).occurs 139 = false) :
    Rule (all 140 (all 141 p)) (all 139 (all 140 q)) := by
  let H := all 140 (all 141 p)
  have d : Seq [H] H := Seq.top
  have a : Seq [H] (all 141 (p.change 140 139)) := d.inst 139 u
  have t : Seq [H] ((p.change 140 139).change 141 140) := a.inst 140 v
  rw [e] at t
  exact (Seq.gen 139 (Seq.gen 140 t (by simp [Fresh,H,occurs]))
    (by simp [Fresh,H,f])).intro.proof

private def at165 (f : B.ArithGraph.Ternary) := all 140 (all 141
  (imp (conj (N 140) (N 141)) (uniqueAt
    (OpenB.read (f (140 : Fin 165) 141 142))
    (OpenB.read (f (140 : Fin 165) 141 143)))))

private def useAdd : Rule addLaw (at165 B.ArithGraph.addition) := by
  have a := Scale.liftAdd.specSelf.specSelf.specSelf
  have b : Seq [] (imp (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 143))
      (OpenB.read (B.ArithGraph.addition (140 : Fin 160) 141 143))) :=
    (Seq.mp.liftTree IterScale.add165).spec.spec.inst 143 (by decide +kernel)
  exact underAll 140 (underAll 141 (underImp _ (uniqueMap a b.proof)))

private def useMul : Rule mulLaw (at165 B.ArithGraph.multiplication) := by
  have a := IterScale.mul160.specSelf.specSelf.specSelf
  have b : Seq [] (imp (OpenB.read (B.ArithGraph.multiplication (140 : Fin 165) 141 143))
      (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 143))) :=
    (Seq.mp.liftTree Scale.lowerMul).spec.spec.inst 143 (by decide +kernel)
  exact underAll 140 (underAll 141 (underImp _ (uniqueMap a b.proof)))

def mulStep : Rule addLaw (operand .mul) :=
  cut useAdd (swapArguments (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

def powStep : Rule mulLaw (operand .pow) :=
  cut useMul (swapArguments (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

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
