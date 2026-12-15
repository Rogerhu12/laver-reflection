import LTF.HUGE.Pointwise
import LTF.GROWTH.Machine

/-! A single interface for the two branches. The first three inputs
are sufficient for the arithmetic and reflection comparisons. The
last two concern growth and are independent of removal of choice. -/
namespace LTF.Transfer
open Laver.Arith (PA)

structure Comparison : Prop where
  choice : HUGE.ChoiceRemoval
  seed : HUGE.Finite.SeedProof
  ultrapower : HUGE.Finite.CollapseProof

/-- Work directly in arbitrary first-order models of the literal ZFC
checker. The conversion to finite tapes is internal to this branch. -/
theorem Comparison.ofModels (choice : HUGE.ChoiceRemoval)
    (seed : HUGE.Standard.SeedStatement) (ultra : HUGE.Standard.CollapseStatement) :
    Comparison :=
  ⟨choice,HUGE.Standard.seedOfModels (HUGE.Standard.seedMeaning seed),
    HUGE.Standard.collapseOfModels (HUGE.Standard.collapseMeaning ultra)⟩

structure Growth : Prop where
  witness : GROWTH.FiniteWitness
  small : GROWTH.SmallTrial

structure Remaining : Prop where
  toComparison : Comparison
  toGrowth : Growth

def Arithmetic : Prop := PA (EquivAr HUGE.prfHuge LaverReflection.prfTE)
def Reflection : Prop := PA (.iff LaverReflection.LT HUGE.RFNHuge)
def WitnessBound : Prop := PA (GROWTH.Bound HUGE.prfHuge)

theorem Comparison.forward (h : Comparison) : HUGE.E_to_H :=
  HUGE.instantiateSeed (HUGE.Finite.seed.mp h.seed)

theorem Comparison.backward (h : Comparison) : HUGE.H_to_E :=
  HUGE.instantiateCollapse (HUGE.Finite.collapse.mp h.ultrapower)

theorem Comparison.measures (h : Comparison) : HUGE.Measures :=
  HUGE.compareSchemes (fun A _ _ => HUGE.Rows.replaceHuge (h.forward A))
    (fun A _ _ => HUGE.Rows.replaceEmbedding (h.backward A))

theorem comparison (h : Comparison) : Arithmetic ∧ Reflection :=
  ⟨HUGE.arithmeticOf h.measures h.choice,HUGE.reflectionOf h.measures h.choice⟩

theorem pureGrowth (h : Growth) : PA (GROWTH.Bound LaverReflection.prfTE) :=
  GROWTH.pureBound h.witness h.small

theorem programs (h : Remaining) : PA GROWTH.Machine.programBound :=
  GROWTH.Machine.bound h.toGrowth.witness h.toGrowth.small
    h.toComparison.measures h.toComparison.choice

theorem assemble (h : Remaining) : Arithmetic ∧ Reflection ∧ WitnessBound := by
  obtain ⟨arith,reflect⟩ := comparison h.toComparison
  exact ⟨arith,reflect,GROWTH.pullback arith (pureGrowth h.toGrowth)⟩

#check (assemble : Remaining →
  PA (EquivAr HUGE.prfHuge LaverReflection.prfTE) ∧
  PA (.iff LaverReflection.LT HUGE.RFNHuge) ∧
  PA (GROWTH.Bound HUGE.prfHuge))
#print axioms Comparison.ofModels
#print axioms comparison
#print axioms pureGrowth
#print axioms programs
#print axioms assemble
end LTF.Transfer
