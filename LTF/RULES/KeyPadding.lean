import LTF.RULES.KeyReading
import LTF.RULES.RawNameBound

/-! A witness can be carried at an irrelevant internal coordinate.
It is then eligible for the actual selector, while the global key
reading is unchanged. This does not claim invariance of old signs. -/
namespace LTF.RULES.KeyReading
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h c e i y z : M}

theorem padding (wf : WF c)
    (admitted : Assignment.Admissible (names h) e) (domain : names h z) :
    ∃ f, Assignment.Admissible (names h) f ∧
      Assignment.Change e c z f ∧ (Read h c e ↔ Read h c f) ∧
      chart selector i y f z := by
  obtain ⟨f,change⟩ := Assignment.replaceName c z e
  exact ⟨f,Assignment.preserves admitted domain change,change,
    fresh wf (RawTree.freshCode wf) change,Tower.available i y f c z change.1⟩

/-- The padding coordinate lies above the whole universal, so an
actual update of its binder retains the stored witness. -/
theorem paddingRetained {f v x : M}
    (padding : Assignment.Change e (atom 4 i y) z f)
    (update : Assignment.Change f i x v) :
    Lookup v (atom 4 i y) z := by
  have different : atom 4 i y ≠ i := by
    intro eq
    have smaller := Choice.leftSmall 4 i y
    rw [eq] at smaller
    exact lt_irrefl i smaller
  exact update.2 (atom 4 i y) different z padding.1

theorem eligibleAfterUpdate {f v x : M}
    (padding : Assignment.Change e (atom 4 i y) z f)
    (update : Assignment.Change f i x v) (j a : M) :
    chart selector j a v z :=
  Tower.available j a v (atom 4 i y) z (paddingRetained padding update)

theorem graphFresh {f u d : M} (wf : WF c)
    (absent : LTF.LA2.Checker.Absent i c) (change : Assignment.Change e i z f) :
    Key.Graph u e c d ↔ Key.Graph u f c d := by
  constructor
  · intro graph
    obtain ⟨r,other⟩ := Key.total f c u
    have eq := Key.absentChange wf absent change graph other
    rwa [← eq] at other
  · intro graph
    obtain ⟨r,other⟩ := Key.total e c u
    have eq := Key.absentChange wf absent change other graph
    rwa [eq] at other

/-- One wholly internal fresh index lies above both the source code
and any specified binder. The chosen update is the actual least one. -/
theorem paddingFresh (wf : WF c)
    (admitted : Assignment.Admissible (names h) e) (domain : names h z) :
    ∃ j f, lt c j ∧ lt i j ∧ LTF.LA2.Checker.Absent j c ∧
      Choice.Next e j z f ∧ Assignment.Admissible (names h) f ∧
      (∀ d, Key.Graph (num 0) e c d ↔ Key.Graph (num 0) f c d) ∧
      chart selector i y f z := by
  let j := S (add c i)
  have sourceLow : lt c j := lt_of_le_of_lt (le_add_right c i) (lt_succ_self _)
  have binderLow : lt i j := lt_of_le_of_lt (le_add_left c i) (lt_succ_self _)
  have absent := RawTree.freshAbove wf (.inl sourceLow)
  obtain ⟨f,next⟩ := Choice.nextExists e j z
  exact ⟨j,f,sourceLow,binderLow,absent,next,
    Assignment.preserves admitted domain next.1,
    fun _ => graphFresh wf absent next.1,
    Tower.available i y f j z next.1.1⟩

#print axioms padding
#print axioms paddingRetained
#print axioms eligibleAfterUpdate
#print axioms paddingFresh
end LTF.RULES.KeyReading
