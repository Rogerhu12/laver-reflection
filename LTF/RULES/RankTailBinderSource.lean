import LTF.RULES.RankTailNegativeSource
import LTF.RULES.RankTailAssignmentCopy
import LTF.RULES.RankTailParentResponses
import LTF.RULES.KeyAgreement

/-! Genuine source transport along the bound coordinate. Positive
universals answer every update and can be recertified at any value of
their own binder. A negative universal is recertified at its actual
countervalue; that value is then literally present in the new
assignment and is a permitted selector at every height.

These are same-formula constructions. No unrestricted invariance
under value-key aliases or raw substitution is asserted. -/
namespace LTF.RULES.RankTail.BinderSource
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next chart)
open Tower (names selector)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h degree i a e f z p s negP negS : M}

/-- Updating the bound coordinate preserves the actual whole-head
key, including under an arbitrary existing protected scope. -/
theorem keyAtChange {scope key : M}
    (wf : LA2.Checker.WF a) (change : Assignment.Change e i z f)
    (source : Key.Graph scope e (atom 4 i a) key) :
    Key.Graph scope f (atom 4 i a) key := by
  obtain ⟨out,graph⟩ := Key.total f (atom 4 i a) scope
  have same := Key.absentChange (RawTree.wfAllIntro i wf)
    (RawTree.absentAllBound i a) change source graph
  exact same.symm ▸ graph

/-- A new genuine positive singleton is supplied at the new
assignment. Its body supports retain the strict parent degree. -/
theorem positive
    (source : Live h p s) (marked : mark p (atom 4 i a) e)
    (rank : Degree (atom 4 i a) degree)
    (change : Assignment.Change e i z f) :
    ∃ one, RankedLive h (S degree) one (num 0) ∧
      mark one (atom 4 i a) f ∧
      LocalForces one (num 0) (atom 4 i a) f True := by
  have wf := NormImages.wfAll (source.formed (.inl marked))
  have good (value : M) (domain : names h value) (updated : M)
      (next : Next f i value updated) (challenge : M) :
      ∃ u v, Mask h challenge u v ∧
        RankPersistent.Closed degree u v ∧ LocalForces u v a updated True := by
    have original := ParentResponses.overwriteNext change next
    obtain ⟨lowP,lowS,lower,forced⟩ :=
      positiveBody source marked rank domain original
    obtain ⟨u,v,mask,keep,closed⟩ := lower challenge
    exact ⟨u,v,mask,closed,forced.mono keep⟩
  obtain ⟨one,_,hit,forced,ranked⟩ := genLower wf rank good
  exact ⟨one,ranked,hit,forced⟩

/-- The witness is selected from the original negative source once.
At every actual code for that witness update, both the false body and
a new negative universal singleton are genuinely certified. The new
selector is proved by its actual lookup, not by comparing old and new
numeric budgets. -/
theorem negative
    (source : Live h p s) (marked : mark s (atom 4 i a) e)
    (rank : Degree (atom 4 i a) degree) :
    ∃ value, names h value ∧ chart selector i a e value ∧
      ∀ target, Assignment.Change e i value target →
        ∃ one bodyP bodyS,
          RankedLive h (S degree) (num 0) one ∧
          mark one (atom 4 i a) target ∧
          LocalForces (num 0) one (atom 4 i a) target False ∧
          RankedLive h degree bodyP bodyS ∧ LocalForces bodyP bodyS a target False := by
  obtain ⟨value,updated,u,v,domain,allowed,next,lower,forced⟩ :=
    NegativeSource.body source marked rank
  have wf := NormImages.wfAll (source.formed (.inr marked))
  refine ⟨value,domain,allowed,?_⟩
  intro target change
  have smallest : le updated target :=
    le_of_not_lt (fun less => next.2 target less change)
  obtain ⟨bodyP,bodyS,bodyLive,bodyFalse⟩ :=
    AssignmentCopy.enlarge smallest (Copy.updates change next.1) lower forced
  obtain ⟨actual,atTarget⟩ := Choice.nextExists target i value
  have original := ParentResponses.overwriteNext change atTarget
  have same : actual = updated := Choice.nextUnique original next
  subst actual
  have selected : chart selector i a target value :=
    Tower.available i a target i value change.1
  have bad (challenge : M) : ∃ lowP lowS, Mask h challenge lowP lowS ∧
      RankPersistent.Closed degree lowP lowS ∧
      LocalForces lowP lowS a updated False := by
    obtain ⟨lowP,lowS,mask,keep,closed⟩ := lower challenge
    exact ⟨lowP,lowS,mask,closed,forced.mono keep⟩
  obtain ⟨one,_,hit,denied,ranked⟩ :=
    negativeLower wf rank domain selected atTarget bad
  exact ⟨one,bodyP,bodyS,ranked,hit,denied,bodyLive,bodyFalse⟩

/-- Opposite genuine sources at assignments differing only at their
own binder are compared at the very same actual counter update.
The only completion hypothesis is at the strict parent degree. -/
theorem oppositeAfterUpdate
    (positiveSource : Live h p s)
    (negativeSource : Live h negP negS)
    (yes : mark p (atom 4 i a) e)
    (no : mark negS (atom 4 i a) f)
    (rank : Degree (atom 4 i a) degree)
    (change : Assignment.Change e i z f)
    (typed : Assignment.Admissible (names h) e)
    (joint : Joint h degree) : False := by
  obtain ⟨value,updated,u,v,domain,_,next,negative,denied⟩ :=
    NegativeSource.body negativeSource no rank
  have original := ParentResponses.overwriteNext change next
  obtain ⟨lowP,lowS,positive,forced⟩ :=
    positiveBody positiveSource yes rank domain original
  obtain ⟨commonP,commonS,common,keepNegative,keepPositive⟩ :=
    negative.merge positive
  obtain ⟨table,actual⟩ :=
    localCompletion (fun cut => joint commonP commonS common cut)
      (Assignment.preserves typed domain original.1) (S a)
  exact ((denied.mono keepNegative) table actual).mp
    (((forced.mono keepPositive) table actual).mpr trivial)

#print axioms keyAtChange
#print axioms positive
#print axioms negative
#print axioms oppositeAfterUpdate
end LTF.RULES.RankTail.BinderSource
