import LTF.DESCENT.CalcInduction

/-! The final reading computes the three operations on all digits
of its internal omega. Each successor clause uses the result of the
previous calculation with the operand order of the recursion formula. -/
namespace LTF.TOPQUOT
open LTF.A.Model (Ops IsPA)
open LTF.B.ArithGraph
variable {M X : Type} [Ops M] [IsPA M]

namespace Kit
variable {D : Table M} (L : Kit D.raw) (A : D.Arithmetic) {i j k p z : M}

private theorem digitAlong (e : D.E i j) (h : L.Digit A j) : L.Digit A i := by
  have good : L.Retained i := by
    unfold Retained
    rw [L.outerEq e]
    exact h.2.1
  refine ⟨(D.congr e (D.equiv.refl A.block)).mpr h.1,good,?_⟩
  rw [L.labelEq e]
  exact h.2.2

theorem calcAdd (hi : L.Digit A i) (hj : L.Digit A j) :
    L.Digit A (A.add i j) ∧ ∀ z, AddGraph L.world.mem (L.label i) (L.label j) z ↔
      z = L.label (A.add i j) := by
  apply L.calculateOp A (b := Eq) (d := fun _ => B.IsSucc L.world.mem) A.plus addition
    (fun _ => holds_addition (m := 4) 1 0 3)
    (fun _ _ hx hy => L.ambient.addGraph (L.bankInductive A) hx hy) hi hj
  · have e := A.addZero i hi.1
    exact ⟨L.digitAlong A e hi,(L.labelEq e).symm⟩
  intro k hk prev
  have e := A.addSucc i k hi.1 hk.1
  refine ⟨L.digitAlong A e (L.digitSucc A prev),?_⟩
  rw [L.labelEq e]
  exact L.succLabel A prev.1 prev.2.1

theorem calcMul (hi : L.Digit A i) (hj : L.Digit A j) :
    L.Digit A (A.mul i j) ∧ ∀ z, MulGraph L.world.mem (L.label i) (L.label j) z ↔
      z = L.label (A.mul i j) := by
  apply L.calculateOp A (b := fun _ => B.IsNum L.world.mem 0)
    (d := fun x u => AddGraph L.world.mem u x) A.times multiplication
    (fun _ => holds_multiplication (m := 4) 1 0 3)
    (fun _ _ hx hy => L.ambient.mulGraph (L.bankInductive A) hx hy) hi hj
  · have e := A.mulZero i hi.1
    refine ⟨L.digitAlong A e (L.digitZero A),?_⟩
    rw [L.labelEq e]
    exact L.emptyLabel A
  intro k hk prev
  have e := A.mulSucc i k hi.1 hk.1
  obtain ⟨out,read⟩ := L.calcAdd A prev hi
  exact ⟨L.digitAlong A e out,(read _).mpr (L.labelEq e)⟩

theorem calcPow (hi : L.Digit A i) (hj : L.Digit A j) :
    L.Digit A (A.pow i j) ∧ ∀ z, PowGraph L.world.mem (L.label i) (L.label j) z ↔
      z = L.label (A.pow i j) := by
  apply L.calculateOp A (b := fun _ => B.IsNum L.world.mem 1)
    (d := fun x u => MulGraph L.world.mem u x) A.power exponentiation
    (fun _ => holds_exponentiation (m := 4) 1 0 3)
    (fun _ _ hx hy => L.ambient.powGraph (L.bankInductive A) hx hy) hi hj
  · have e := A.powZero i hi.1
    refine ⟨L.digitAlong A e (L.digitSucc A (L.digitZero A)),?_⟩
    rw [L.labelEq e]
    exact ⟨L.label A.zero,L.emptyLabel A,L.succLabel A A.start (L.zeroRetained A)⟩
  intro k hk prev
  have e := A.powSucc i k hi.1 hk.1
  obtain ⟨out,read⟩ := L.calcMul A prev hi
  exact ⟨L.digitAlong A e out,(read _).mpr (L.labelEq e)⟩

theorem calculation : L.Calculation A where
  cover _ h := L.covers A h
  down _ _ h m := L.digitDown A h m
  equal _ _ h k := L.digitEq A h k
  less _ _ h k := L.digitMem A h k
  zero := L.digitZero A
  empty := L.emptyLabel A
  succ _ h := L.digitSucc A h
  next _ h := L.succLabel A h.1 h.2.1
  add _ _ h k := L.calcAdd A h k
  mul _ _ h k := L.calcMul A h k
  pow _ _ h k := L.calcPow A h k

#print axioms calculation
end Kit
end LTF.TOPQUOT
