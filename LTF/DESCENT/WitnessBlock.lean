import LTF.DESCENT.SingleTrial
import LTF.H6.BlockSyntax

/-! Interpret the actual existential block on the upper quotient.
A numerical witness need only belong to its internal omega. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6 LTF.DESCENT.Code
open LTF.B.ArithGraph (InOmega)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X)

def reads (p e : M) := w.holds (Repair.code p) e

theorem readsDef : Definable₂ w.reads := by
  have graph (p e : M) : w.reads p e ↔ ∃ q, Repair.code p = q ∧ w.holds q e := by
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,rfl,h⟩ => h⟩
  unfold Definable₂
  simp only [graph]
  apply dp_ex
  apply dp_and
  · apply app₂ (Repair.defined (M := M)) <;> apply dt_var
  apply app₂ w.defined <;> apply dt_var

theorem readEx (i p e : M) : w.reads (Binders.existsAt i p) e ↔
    ∃ x, w.reads p (w.put e i x) := by
  change w.holds (Repair.code (someF i p)) e ↔ _
  rw [someF,Repair.negOp,Repair.allOp,Repair.negOp]
  exact w.someAt i (Repair.code p) e

theorem readAnd (p q e : M) : w.reads (Binders.conj p q) e ↔
    w.reads p e ∧ w.reads q e := by
  change w.holds (Repair.code (conj p q)) e ↔ _
  rw [conj,Repair.negOp,Repair.impOp,Repair.negOp]
  exact w.conjAt (Repair.code p) (Repair.code q) e

theorem readEq (i j e : M) : w.reads (Binders.bin 0 i j) e ↔ w.value e i = w.value e j := by
  change w.holds (Repair.code (equal i j)) e ↔ _
  rw [Repair.eqOp,w.eqAt]

theorem readNat (d e : M) : w.reads (Binders.natGuard (add d (num 3))) e ↔
    InOmega w.mem (w.value e (add d (num 3))) := by
  have ne : add d (num 3) ≠ num 0 := by
    rw [numeral 2,add_succ]
    exact succ_ne_zero _
  have fixed (u : M) : w.reads (num (B.ArithGraph.natural (m := 1) 0).body.code) u ↔
      InOmega w.mem (w.value u (num 0)) := by
    rw [reads,Repair.sameCode (wfNumeral _),w.standard,B.ArithGraph.holds_natural]
    rfl
  simp only [Binders.natGuard,w.readEx,w.readAnd,w.readEq,w.here,w.other _ _ ne,fixed]
  exact ⟨fun ⟨_,h,k⟩ => h ▸ k,fun h => ⟨_,rfl,h⟩⟩

theorem readWrapper (d p e : M) : w.reads (Binders.wrapper d p) e ↔
    ∃ x, InOmega w.mem x ∧ w.reads p (w.put e (add d (num 3)) x) := by
  simp only [Binders.wrapper,w.readEx,w.readAnd,w.readNat,w.here]

end LTF.DESCENT.World
