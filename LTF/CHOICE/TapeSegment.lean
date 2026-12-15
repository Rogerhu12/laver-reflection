import LTF.CHOICE.TapeReadRules
import LTF.DESCENT.RepairOps

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

variable (A : X) (x₀ : {x // r x A})

def judge (p e : M) := D.Sat A x₀ (Repair.code p) e

theorem judgeDef : Definable₂ (D.judge A x₀) := by
  have h (p e : M) : D.judge A x₀ p e ↔ ∃ q, Repair.code p = q ∧ D.Sat A x₀ q e :=
    ⟨fun t => ⟨_,rfl,t⟩,fun ⟨q,g,t⟩ => by subst q; exact t⟩
  simp only [Definable₂,h]
  apply dp_ex
  exact dp_and (app₂ (R := fun p q : M => DESCENT.Repair.code p = q) Repair.defined (dt_var 1) (dt_var 0))
    (app₂ (D.satDef A x₀) (dt_var 0) (dt_var 2))

noncomputable def world : World M {x // r x A} where
  toNaming := D.names A x₀
  mem x y := r x.val y.val
  holds := D.judge A x₀
  defined := D.judgeDef A x₀
  eqAt i j e := by
    rw [judge,Repair.eqOp]
    exact (D.equalAt A x₀ i j).sat e
  memAt i j e := by
    rw [judge,Repair.memOp]
    exact (D.memberAt A x₀ i j).sat e
  negAt a e := by
    rw [judge,Repair.negOp]
    exact (D.negativeAt A x₀ (D.correct A x₀ (Repair.formed a))).sat e
  impAt a b e := by
    rw [judge,Repair.impOp]
    exact (D.implicationAt A x₀ (D.correct A x₀ (Repair.formed a))
      (D.correct A x₀ (Repair.formed b))).sat e
  allAt i a e := by
    rw [judge,Repair.allOp]
    exact (D.everyAt A x₀ i (D.correct A x₀ (Repair.formed a))).sat e

theorem inclusionDef :
    Definable₂ (fun i j => ((D.world A x₀).read i).val = D.read j) :=
  D.clipDef A x₀

theorem holdsAt {p : M} (w : LA2.Checker.WF p) (e : M) :
    (D.world A x₀).holds p e ↔ D.Sat A x₀ p e := by
  change D.Sat A x₀ (Repair.code p) e ↔ _
  rw [Repair.sameCode w]

#print axioms world
#print axioms inclusionDef
end LTF.CHOICE.TapeModel.Data
