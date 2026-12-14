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
  have different : atom 4 i y ≠ i :=
    fun eq => lt_irrefl i (eq ▸ Choice.leftSmall 4 i y)
  exact update.2 (atom 4 i y) different z padding.1

theorem eligibleAfterUpdate {f v x : M}
    (padding : Assignment.Change e (atom 4 i y) z f)
    (update : Assignment.Change f i x v) (j a : M) :
    chart selector j a v z :=
  Tower.available j a v (atom 4 i y) z (paddingRetained padding update)

#print axioms padding
#print axioms paddingRetained
#print axioms eligibleAfterUpdate
end LTF.RULES.KeyReading
