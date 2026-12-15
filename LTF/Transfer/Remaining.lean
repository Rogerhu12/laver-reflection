import LTF.HUGE.Closed
import LTF.GROWTH.Machine

/-! A single interface for the two branches. The first three inputs
are sufficient for the arithmetic and reflection comparisons. The
last two concern growth and are independent of removal of choice. -/
namespace LTF.Transfer
open Laver.Arith (PA)

structure Comparison : Prop where
  choice : HUGE.ChoiceRemoval
  seed : HUGE.E_to_H
  ultrapower : HUGE.H_to_E

structure Growth : Prop where
  witness : GROWTH.FiniteWitness
  small : GROWTH.SmallTrial

structure Remaining : Prop where
  toComparison : Comparison
  toGrowth : Growth

def Arithmetic : Prop := PA (EquivAr HUGE.prfHuge LaverReflection.prfTE)
def Reflection : Prop := PA (.iff LaverReflection.LT HUGE.RFNHuge)
def WitnessBound : Prop := PA (GROWTH.Bound HUGE.prfHuge)

theorem comparison (h : Comparison) : Arithmetic ∧ Reflection := by
  have applied : HUGE.EmbeddingsToMeasures := fun A _ _ => HUGE.Rows.replaceHuge (h.seed A)
  have lifted : HUGE.MeasuresToEmbeddings := fun A _ _ => HUGE.Rows.replaceEmbedding (h.ultrapower A)
  exact ⟨HUGE.comparePure applied lifted h.choice,HUGE.reflectHuge applied lifted h.choice⟩

theorem pureGrowth (h : Growth) : PA (GROWTH.Bound LaverReflection.prfTE) :=
  GROWTH.pureBound h.witness h.small

theorem programs (h : Remaining) : PA GROWTH.Machine.programBound := by
  have e : HUGE.EmbeddingsToMeasures := fun A _ _ => HUGE.Rows.replaceHuge (h.toComparison.seed A)
  have u : HUGE.MeasuresToEmbeddings := fun A _ _ => HUGE.Rows.replaceEmbedding (h.toComparison.ultrapower A)
  exact GROWTH.Machine.bound h.toGrowth.witness h.toGrowth.small
    (HUGE.compareSchemes e u) h.toComparison.choice

theorem assemble (h : Remaining) : Arithmetic ∧ Reflection ∧ WitnessBound := by
  obtain ⟨arith,reflect⟩ := comparison h.toComparison
  exact ⟨arith,reflect,GROWTH.pullback arith (pureGrowth h.toGrowth)⟩

#check (assemble : Remaining →
  PA (EquivAr HUGE.prfHuge LaverReflection.prfTE) ∧
  PA (.iff LaverReflection.LT HUGE.RFNHuge) ∧
  PA (GROWTH.Bound HUGE.prfHuge))
#print axioms comparison
#print axioms pureGrowth
#print axioms programs
#print axioms assemble
end LTF.Transfer
