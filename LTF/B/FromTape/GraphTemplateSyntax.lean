import LTF.B.FromTape.GraphTemplate
import LTF.B.FromTape.WitnessNormalFunctionIndex

/-! Read the independent arithmetic graph one constructor at a time.
The recursion base and next graph remain opaque Formula arguments.
These are the GraphTemplate builders, not the ArithGraph builders. -/
namespace LTF.B.FromTape.GraphTemplateSyntax
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Normal.Indexed
  (empty successor pair ordered entry function inductiveSet natural)

theorem emptyEq (x n : Nat) :
    fromB (GraphTemplate.emptyZ x n) = empty x n := rfl

theorem successorEq (x y n : Nat) :
    fromB (GraphTemplate.succZ x y n) = successor x y n := rfl

theorem pairEq (p x y n : Nat) :
    fromB (GraphTemplate.pairZ p x y n) = pair p x y n := rfl

theorem orderedEq (p x y n : Nat) :
    fromB (GraphTemplate.ordered p x y n) = ordered p x y n := by
  change ex n (ex (n+1)
    (conj (fromB (GraphTemplate.pairZ n x x (n+2)))
      (conj (fromB (GraphTemplate.pairZ (n+1) x y (n+2)))
        (fromB (GraphTemplate.pairZ p n (n+1) (n+2)))))) = _
  simp only [pairEq]
  rfl

theorem entryEq (f x y n : Nat) :
    fromB (GraphTemplate.atZ f x y n) = entry f x y n := by
  change ex n (conj (mem n f) (fromB (GraphTemplate.ordered n x y (n+1)))) = _
  rw [orderedEq]
  rfl

theorem functionEq (f d n : Nat) :
    fromB (GraphTemplate.functionOn f d n) = function f d n := by
  change conj
    (all n (imp (mem n f)
      (ex (n+1) (conj (mem (n+1) d)
        (ex (n+2) (fromB (GraphTemplate.ordered n (n+1) (n+2) (n+3))))))))
    (all n (imp (mem n d)
      (ex (n+1) (conj (fromB (GraphTemplate.atZ f n (n+1) (n+2)))
        (all (n+2) (imp (fromB (GraphTemplate.atZ f n (n+2) (n+3)))
          (eq (n+1) (n+2)))))))) = _
  simp only [orderedEq,entryEq]
  rfl

theorem inductiveEq (x n : Nat) :
    fromB (GraphTemplate.inductiveSet x n) = inductiveSet x n := by
  change conj (ex n (conj (mem n x) (fromB (GraphTemplate.emptyZ n (n+1)))))
    (all n (imp (mem n x)
      (ex (n+1) (conj (mem (n+1) x)
        (fromB (GraphTemplate.succZ n (n+1) (n+2))))))) = _
  simp only [emptyEq,successorEq]
  rfl

theorem naturalEq (x n : Nat) :
    fromB (GraphTemplate.natZ x n) = natural x n := by
  change all n (imp (fromB (GraphTemplate.inductiveSet n (n+1))) (mem x n)) = _
  rw [inductiveEq]
  rfl

def one (x n : Nat) :=
  ex n (conj (empty n (n+1)) (successor n x (n+1)))

theorem oneEq (x n : Nat) :
    fromB (GraphTemplate.exZ (fun o =>
      GraphTemplate.joinZ ZFHelpers.andF (GraphTemplate.emptyZ o)
        (GraphTemplate.succZ o x)) n) = one x n := by
  change ex n (conj (fromB (GraphTemplate.emptyZ n (n+1)))
    (fromB (GraphTemplate.succZ n x (n+1)))) = _
  rw [emptyEq,successorEq]
  rfl

def initial (n f o : Nat) (base : Formula) :=
  ex n (conj base (entry f o n (n+1)))

def rows (n f y : Nat) (next : Formula) :=
  all n (imp (mem n y) (ex (n+1) (ex (n+2) (ex (n+3)
    (conj (successor n (n+1) (n+4))
      (conj (entry f n (n+2) (n+4))
        (conj (entry f (n+1) (n+3) (n+4)) next)))))))

def shell (n y z : Nat) (base next : Formula) :=
  ex n (ex (n+1) (ex (n+2)
    (conj (successor y n (n+3))
      (conj (function (n+1) n (n+3))
        (conj (empty (n+2) (n+3))
          (conj (initial (n+3) (n+1) (n+2) base)
            (conj (entry (n+1) y z (n+3)) (rows (n+3) (n+1) y next))))))))

private def initialZ (base : Nat → GraphTemplate.Z) (f o : Nat) :=
  GraphTemplate.exZ fun b =>
    GraphTemplate.joinZ ZFHelpers.andF (base b) (GraphTemplate.atZ f o b)

private def rowsZ (next : Nat → Nat → GraphTemplate.Z) (f y : Nat) :=
  GraphTemplate.onSet y fun i => GraphTemplate.ex₃ fun j u v =>
    GraphTemplate.joinZ ZFHelpers.andF (GraphTemplate.succZ i j)
      (GraphTemplate.joinZ ZFHelpers.andF (GraphTemplate.atZ f i u)
        (GraphTemplate.joinZ ZFHelpers.andF (GraphTemplate.atZ f j v) (next u v)))

private theorem initialEq (base : Nat → GraphTemplate.Z) (f o n : Nat) :
    fromB (initialZ base f o n) =
      initial n f o (fromB (base n (n+1))) := by
  change ex n (conj (fromB (base n (n+1)))
    (fromB (GraphTemplate.atZ f o n (n+1)))) = _
  rw [entryEq]
  rfl

private theorem rowsEq (next : Nat → Nat → GraphTemplate.Z) (f y n : Nat) :
    fromB (rowsZ next f y n) =
      rows n f y (fromB (next (n+2) (n+3) (n+4))) := by
  change all n (imp (mem n y) (ex (n+1) (ex (n+2) (ex (n+3)
    (conj (fromB (GraphTemplate.succZ n (n+1) (n+4)))
      (conj (fromB (GraphTemplate.atZ f n (n+2) (n+4)))
        (conj (fromB (GraphTemplate.atZ f (n+1) (n+3) (n+4)))
          (fromB (next (n+2) (n+3) (n+4)))))))))) = _
  simp only [successorEq,entryEq]
  rfl

theorem iterateEq (base : Nat → GraphTemplate.Z)
    (next : Nat → Nat → GraphTemplate.Z) (y z n : Nat) :
    fromB (GraphTemplate.iterateZ base next y z n) =
      shell n y z (fromB (base (n+3) (n+4)))
        (fromB (next (n+5) (n+6) (n+7))) := by
  change ex n (ex (n+1) (ex (n+2)
    (conj (fromB (GraphTemplate.succZ y n (n+3)))
      (conj (fromB (GraphTemplate.functionOn (n+1) n (n+3)))
        (conj (fromB (GraphTemplate.emptyZ (n+2) (n+3)))
          (conj (fromB (initialZ base (n+1) (n+2) (n+3)))
            (conj (fromB (GraphTemplate.atZ (n+1) y z (n+3)))
              (fromB (rowsZ next (n+1) y (n+3)))))))))) = _
  simp only [successorEq,functionEq,emptyEq,initialEq,entryEq,rowsEq]
  rfl

def addition (n x y z : Nat) :=
  shell n y z (eq x (n+3)) (successor (n+5) (n+6) (n+7))

def multiplication (n x y z : Nat) :=
  shell n y z (empty (n+3) (n+4)) (addition (n+7) (n+5) x (n+6))

def exponentiation (n x y z : Nat) :=
  shell n y z (one (n+3) (n+4)) (multiplication (n+7) (n+5) x (n+6))

theorem additionEq (x y z n : Nat) :
    fromB (GraphTemplate.addZ x y z n) = addition n x y z := by
  unfold GraphTemplate.addZ
  rw [iterateEq]
  change shell n y z (eq x (n+3))
    (fromB (GraphTemplate.succZ (n+5) (n+6) (n+7))) = _
  rw [successorEq]
  rfl

theorem multiplicationEq (x y z n : Nat) :
    fromB (GraphTemplate.mulZ x y z n) = multiplication n x y z := by
  unfold GraphTemplate.mulZ
  rw [iterateEq]
  change shell n y z (fromB (GraphTemplate.emptyZ (n+3) (n+4)))
    (fromB (GraphTemplate.addZ (n+5) x (n+6) (n+7))) = _
  rw [emptyEq,additionEq]
  rfl

theorem exponentiationEq (x y z n : Nat) :
    fromB (GraphTemplate.powZ x y z n) = exponentiation n x y z := by
  unfold GraphTemplate.powZ
  rw [iterateEq]
  rw [oneEq,multiplicationEq]
  rfl

#print axioms iterateEq
#print axioms additionEq
#print axioms multiplicationEq
#print axioms exponentiationEq
end LTF.B.FromTape.GraphTemplateSyntax
