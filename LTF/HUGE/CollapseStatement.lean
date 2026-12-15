import LTF.HUGE.Pointwise
import LTF.HUGE.Set.Embedding
import LTF.HUGE.Set.Measure
import LTF.HUGE.Collapse.Finish

/-! Read the internal measure axiom twice above the prescribed
index. Keep the original index as the argument of the conclusion. -/
namespace LTF.HUGE.Standard

theorem collapse : CollapseStatement := by
  intro A r Z a b c u v h
  exact (Z.embedding a).mpr (collapseSemantic A r Z a b c u v ((Z.measure c).mp h))

theorem collapseTape : Finite.CollapseProof :=
  collapseOfModels (collapseMeaning collapse)

#check (collapse : CollapseStatement)
#print axioms collapse
#print axioms collapseTape
end LTF.HUGE.Standard
