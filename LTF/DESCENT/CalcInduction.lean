import LTF.DESCENT.CalcProjection
import LTF.DESCENT.CalcFormula
import LTF.DESCENT.RecArithmetic

/-! Induction stays inside the final universe. Its predicate mentions
a set coding the operation and the actual arithmetic formula. Labels
enter only when proving the initial and successor cases. -/
namespace LTF.TOPQUOT
open LTF.A.Model (Ops IsPA)
open LTF.B.ArithGraph
variable {M X : Type} [Ops M] [IsPA M]

open LTF.B.Fm (Holds)
open LTF.DESCENT.Ambient (recRange)
namespace Kit
variable {D : Table M} (L : Kit D.raw) (A : D.Arithmetic) {i j k p z : M}

variable {f : M → M → M} {b : L.Sets → L.Sets → Prop}
  {d : L.Sets → L.Sets → L.Sets → Prop}

theorem calculateOp (op : D.Operation A.block f) (test : Ternary)
    (law : ∀ θ : Nat → L.Sets, Holds L.world.mem θ (test (j := 4) 1 0 3).body ↔
      RecGraph L.world.mem b d (θ 1) (θ 0) (θ 3))
    (single : ∀ x y, InOmega L.world.mem x → InOmega L.world.mem y →
      ∃ z, InOmega L.world.mem z ∧ ∀ v, RecGraph L.world.mem b d x y v ↔ v = z)
    (hi : L.Digit A i) (hj : L.Digit A j)
    (init : L.Digit A (f i A.zero) ∧ b (L.label i) (L.label (f i A.zero)))
    (next : ∀ k, L.Digit A k → L.Digit A (f i k) →
      L.Digit A (f i (A.succ k)) ∧
        d (L.label i) (L.label (f i k)) (L.label (f i (A.succ k)))) :
    L.Digit A (f i j) ∧ ∀ v, RecGraph L.world.mem b d (L.label i) (L.label j) v ↔
      v = L.label (f i j) := by
  obtain ⟨g,read⟩ := L.operationRow A op
  let c := RecGraph L.world.mem b d
  let P := CalcAgreement L.world.mem c g (L.label i)
  have unpack (k : M) (hk : L.Digit A k) (h : P (L.label k)) :
      L.Digit A (f i k) ∧ c (L.label i) (L.label k) (L.label (f i k)) := by
    obtain ⟨z,hz,r⟩ := h
    obtain ⟨kept,eq⟩ := (read i k hi hk z).mp hz
    rw [← eq] at r
    exact ⟨⟨op.closed i k hi.1 hk.1,kept,recRange r⟩,r⟩
  have start : P (L.label A.zero) := by
    have zero := L.digitZero A
    exact ⟨L.label (f i A.zero),(read i _ hi zero _).mpr ⟨init.1.2.1,rfl⟩,
      L.ambient.recStart hi.2.2 zero.2.2 (L.emptyLabel A) init.1.2.2 init.2⟩
  have advance (k : M) (hk : L.Digit A k) (h : P (L.label k)) :
      P (L.label (A.succ k)) := by
    obtain ⟨out,r⟩ := unpack k hk h
    obtain ⟨new,step⟩ := next k hk out
    have succ := L.digitSucc A hk
    refine ⟨L.label (f i (A.succ k)),(read i _ hi succ _).mpr ⟨new.2.1,rfl⟩,?_⟩
    exact L.ambient.recAppend r succ.2.2 (L.succLabel A hk.1 hk.2.1)
      (L.ambient.stepBound (L.bankInductive A) hk.2.2) new.2.2 step
  have cut : G.Slice L.world.mem P := calcSlice L.ambient.cut test law g (L.label i)
  obtain ⟨out,r⟩ := unpack j hj (L.digitInd A cut start advance hj.2.2)
  obtain ⟨z,_,only⟩ := single _ _ hi.2.2 hj.2.2
  have eq := (only _).mp r
  exact ⟨out,fun v => (only v).trans (iff_of_eq (congrArg (fun t => v = t) eq.symm))⟩

#print axioms calculateOp
end Kit
end LTF.TOPQUOT
