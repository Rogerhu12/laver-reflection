import LTF.DESCENT.Fresh
import LTF.DESCENT.Invariant

/-! Internal formula templates. No matrix or binder is decoded to an
external natural number. These are the actual products of the compiled
programs on an arbitrary input in an arbitrary PA model. -/
namespace LTF.DESCENT.Code
open LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
open LTF.RULES LTF.RULES.RawTree
open LTF.B.Raw (A)
open LTF.B.Raw.ZACode
variable {M : Type} [Ops M]

abbrev equal (i j : M) := atom 0 i j
abbrev member (i j : M) := atom 1 i j
abbrev arrow (a b : M) := atom 3 a b
abbrev each (x a : M) := atom 4 x a
def someF (x a : M) := negCode (each x (negCode a))
def conj (a b : M) := negCode (arrow a (negCode b))
def equiv (a b : M) := conj (arrow a b) (arrow b a)

def input (n : M) := add n (num 2)
def output (n : M) := add (input n) (num 1)
def auxiliary (n : M) := add n (num 4)

def separation (n p : M) :=
  let x := num 0
  each (input n) (someF (output n) (each x
    (equiv (member x (output n)) (conj (member x (input n)) p))))

def uniqueOutput (n p : M) :=
  let t := auxiliary n
  let y := num 1
  someF y (conj p (someF t (conj (equal t y) (each y (arrow p (equal y t))))))

def replacement (n p : M) :=
  let x := num 0
  let y := num 1
  let d := member x (input n)
  each (input n) (arrow (each x (arrow d (uniqueOutput n p)))
    (someF (output n) (each y (equiv (member y (output n)) (someF x (conj d p))))))

variable {a b : A} {p x y n : M}

theorem runOne {k : Nat} : Runs (.lit k) p (num k) := rfl
theorem runRoot : Runs A.id p p := rfl

variable [IsPA M]

theorem runNeg (h : Runs a p x) : Runs (negA a) p (negCode x) := RawTree.one 2 h
theorem runAll (h : Runs a p x) (g : Runs b p y) : Runs (allA a b) p (each x y) :=
  two 4 h g
theorem runMem (h : Runs a p x) (g : Runs b p y) : Runs (memA a b) p (member x y) :=
  two 1 h g
theorem runEqual (h : Runs a p x) (g : Runs b p y) : Runs (eqA a b) p (equal x y) :=
  two 0 h g
theorem runArrow (h : Runs a p x) (g : Runs b p y) : Runs (impA a b) p (arrow x y) :=
  two 3 h g
theorem runSome (h : Runs a p x) (g : Runs b p y) : Runs (exA a b) p (someF x y) :=
  runNeg (runAll h (runNeg g))
theorem runConj (h : Runs a p x) (g : Runs b p y) : Runs (andA a b) p (conj x y) :=
  runNeg (runArrow h (runNeg g))
theorem runEquiv (h : Runs a p x) (g : Runs b p y) : Runs (iffA a b) p (equiv x y) :=
  runConj (runArrow h g) (runArrow g h)
theorem increase (h : Runs a p x) (k : Nat) : Runs (a.add (.lit k)) p (add x (num k)) :=
  RawRun.addIff.mpr ⟨_,h,_,runOne,rfl⟩

theorem sep (h : Span.Bound p n) : Runs sepA p (separation n p) := by
  have d := increase h 2
  have r := increase d 1
  exact runAll d (runSome r (runAll runOne
    (runEquiv (runMem runOne r) (runConj (runMem runOne d) runRoot))))

theorem uniq (h : Span.Bound p n) : Runs uniqA p (uniqueOutput n p) := by
  have t := increase h 4
  exact runSome runOne (runConj runRoot (runSome t (runConj (runEqual t runOne)
    (runAll runOne (runArrow runRoot (runEqual runOne t))))))

theorem repl (h : Span.Bound p n) : Runs replA p (replacement n p) := by
  have d := increase h 2
  have r := increase d 1
  exact runAll d (runArrow (runAll runOne (runArrow (runMem runOne d) (uniq h)))
    (runSome r (runAll runOne
      (runEquiv (runMem runOne r) (runSome runOne (runConj (runMem runOne d) runRoot))))))

end LTF.DESCENT.Code
