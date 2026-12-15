import LTF.TOPQUOT.Fold

/-! Computation laws on arbitrary indices, then internal induction
for formation. This works also on nonstandard formula trees. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.RULES LTF.RULES.RawTree LTF.RULES.RawAccess LTF.RULES.RawRun
open LTF.LA2.Checker (WF)
open LTF.DESCENT LTF.DESCENT.Code
open LTF.B.Raw (A)
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]

namespace Language
variable (T : Language)

theorem eqOp (i j : M) : T.code (equal i j) = T.eqTest.applyAt i j := by
  have root := frameNode (num 0) (equal i j) (T.code i) (T.code j)
  have h := mux0 (T.atomHead 0 i j) (T.atomStep 0 i j)
  have m := T.eqTest.run (RawFold.leftFrom root (atomLeft 0 i j))
    (RawFold.rightFrom root (atomRight 0 i j))
  exact RawRun.unique h m

theorem memOp (i j : M) : T.code (member i j) = T.memTest.applyAt i j := by
  have root := frameNode (num 0) (member i j) (T.code i) (T.code j)
  have h := mux1 (T.atomHead 1 i j) (T.atomStep 1 i j)
  have m := T.memTest.run (RawFold.leftFrom root (atomLeft 1 i j))
    (RawFold.rightFrom root (atomRight 1 i j))
  exact RawRun.unique h m

theorem negOp (i : M) : T.code (negCode i) = negCode (T.code i) := by
  have nz : negCode i ≠ num 0 := Repair.positive
  have h := T.node nz (negLeft i) (negRight i)
  have k := head (frameNode (num 0) (negCode i) (T.code i) (T.code (num 0)))
  have m := RawTree.one 2 (frameFirst (num 0) (negCode i) (T.code i) (T.code (num 0)))
  exact RawRun.unique (mux2 k h) m

theorem impOp (i j : M) : T.code (arrow i j) = arrow (T.code i) (T.code j) := by
  have h := mux3 (T.atomHead 3 i j) (T.atomStep 3 i j)
  have m := two 3 (frameFirst (num 0) (arrow i j) (T.code i) (T.code j))
    (frameSecond (num 0) (arrow i j) (T.code i) (T.code j))
  exact RawRun.unique h m

theorem allOp (i j : M) : T.code (each i j) = each i (T.code j) := by
  have root := frameNode (num 0) (each i j) (T.code i) (T.code j)
  have h := mux4 (T.atomHead 4 i j) (T.atomStep 4 i j)
  have m := two 4 (RawFold.leftFrom root (atomLeft 4 i j))
    (frameSecond (num 0) (each i j) (T.code i) (T.code j))
  exact RawRun.unique h m

theorem formationDef : Definable (fun p : M => WF (T.code p)) := by
  have spec (p : M) : WF (T.code p) ↔ ∃ u, T.code p = u ∧ WF u :=
    ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,rfl,h⟩ => h⟩
  simp only [spec]
  unfold Definable WF
  apply dp_ex
  apply dp_and
  · apply app₂ T.defined <;> apply dt_var
  exact app₂ (RawRec.runDef _) (dt_var _) (dt_const _)

theorem formed {p : M} (h : WF p) : WF (T.code p) := by
  apply onFormula (fun x => WF (T.code x)) T.formationDef _ _ _ _ _ h
  · intro i j
    rw [T.eqOp]
    exact T.eqTest.formed i j
  · intro i j
    rw [T.memOp]
    exact T.memTest.formed i j
  · intro a _ ih
    rw [T.negOp]
    exact wfNegIntro ih
  · intro a b _ _ ih jh
    rw [T.impOp]
    exact wfImpIntro ih jh
  intro i a _ ih
  rw [T.allOp]
  exact wfAllIntro i ih

#print axioms defined
#print axioms formed
end Language
end LTF.TOPQUOT
