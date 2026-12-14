import LTF.RULES.RankTailAliasedMarkedDist
import LTF.RULES.RankTailQuantifierFree
import LTF.RULES.RankTailWindowPatch

/-! A true quantifier-free guard is supplied by a genuine finite
atomic diagram. It can therefore be merged with the two actual
source-body supports of aliased distribution. This closes the
negative-source branch without requiring the negative alias to lie
in the positive major's smaller window. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r i a b c sourceBody sourceEnv displayEnv negativeEnv : M}
variable {p s plan top raised chosen z majorKey targetKey : M}

namespace QuantifierFree

/-- Internal Boolean hulls of actual atoms are independent of the
universal terminal bits. No interpretation of a false universal is
used in this calculation. -/
theorem readOrdinary {P : M → Prop} (predicate : Definable P)
    (ordinary : ∀ key, ¬ Truncate.Universal key →
      (P key ↔ Coded.AtomicTruth key))
    (member : Form c) :
    Truncate.Read P c displayEnv ↔ AtomicPrefix.Value c displayEnv := by
  obtain ⟨key,graph⟩ := Key.total displayEnv c (num 0)
  have same : BooleanValue.Truth P key ↔
      BooleanValue.Truth (Coded.Terminal (num 0)) key := by
    apply Patch.Protected.hullAgreement predicate
      (Coded.terminalDefined (num 0)) _ member graph
    intro d terminal family leaf keyGraph
    have shape := leafAtomic (RankBoolean.base family) leaf
    have regular : ¬ Truncate.Universal terminal := by
      obtain ⟨x,y,equal | equal⟩ := shape
      · subst d
        exact Patch.equalKeyOrdinary keyGraph
      · subst d
        exact Patch.memberKeyOrdinary keyGraph
    exact (ordinary terminal regular).trans
      (Coded.terminalOrdinary regular).symm
  exact (Truncate.readAt graph).trans
    (same.trans (Truncate.readAt graph).symm)

theorem windowValue (selected : Patch.Universal chosen)
    (member : Form c) :
    Truncate.Read
      (WindowPatch.Terminal (Coded.Terminal z) h p plan top raised chosen)
      c displayEnv ↔ AtomicPrefix.Value c displayEnv := by
  apply readOrdinary
    (WindowPatch.terminalDefined (Coded.terminalDefined z)
      h p plan top raised chosen) _ member
  intro key regular
  have different : key ≠ chosen :=
    fun same => regular (same.symm ▸ selected)
  constructor
  · rintro (⟨value,_⟩ | same)
    · exact (Coded.terminalOrdinary regular).mp value
    · exact (different same).elim
  · intro value
    exact .inl ⟨(Coded.terminalOrdinary regular).mpr value,.inl regular⟩

end QuantifierFree

/-- The atomic support is actually attached to the persistent
two-body support before the one lower-rank joint table is selected.
Consequently the conclusion concerns the actual value of the guard,
not only its bit in some independently chosen table. -/
theorem AliasedMarkedDistribution.guardFalse
    (query : AliasedMarkedDistribution
      h r i sourceBody sourceEnv a displayEnv c negativeEnv)
    (joint : Joint h r) (large : le (num 16) r)
    (member : QuantifierFree.Form a) :
    ¬ AtomicPrefix.Value a displayEnv := by
  obtain ⟨yes,no,live,keep,covers⟩ :=
    AtomicPrefix.attachRanked query.core.live large query.core.bound
  obtain ⟨table,actual⟩ := joint yes no live query.core.bound
  have atoms : AtomicResponses.AtomicTable h query.core.bound table :=
    fun d e shape typed small => covers.read actual typed small shape
  have reads := QuantifierFree.actualRead actual atoms member
    query.displayedAdmitted query.displayedSmall
  exact fun value => query.excludes (actual.pull keep) (reads.mpr value)

/-- Both sources are literal actual markers, although their codes
and environments may differ from the displayed distribution row.
The only joint-completion assumption is the strict major-rank
induction hypothesis. -/
theorem aliasedQuantifierFreeGuard {j k u v : M}
    (positiveLive : Live h p s) (negativeLive : Live h u v)
    (positive : mark p (atom 4 i sourceBody) sourceEnv)
    (negative : mark v (atom 4 j c) negativeEnv)
    (member : QuantifierFree.Form a) (wb : WF b) (fresh : Absent k a)
    (rank : Degree (atom 4 i sourceBody) r)
    (typedSource : Assignment.Admissible (names h) sourceEnv)
    (typedDisplay : Assignment.Admissible (names h) displayEnv)
    (typedNegative : Assignment.Admissible (names h) negativeEnv)
    (sourceGraph : Key.Graph (num 0) sourceEnv (atom 4 i sourceBody) majorKey)
    (displayGraph : Key.Graph (num 0) displayEnv (atom 4 k (atom 3 a b)) majorKey)
    (targetGraph : Key.Graph (num 0) displayEnv (atom 4 k b) targetKey)
    (negativeGraph : Key.Graph (num 0) negativeEnv (atom 4 j c) targetKey)
    (joint : Joint h r) :
    ¬ AtomicPrefix.Value a displayEnv := by
  obtain ⟨query⟩ := aliasedMarkedDistribution positiveLive negativeLive
    positive negative (QuantifierFree.formed member) wb fresh rank
    typedSource typedDisplay typedNegative sourceGraph displayGraph
    targetGraph negativeGraph
  exact query.guardFalse joint (universalDegreeLower rank) member

/-- Actual degree-window sources feed the preceding construction
directly. No comparison of the negative alias's point with the
positive major's window is assumed or inferred. -/
theorem quantifierFreeWindowNegative
    (source : Live h p s) (joint : Joint h r)
    (member : QuantifierFree.Form a) (wb : WF b) (fresh : Absent i a)
    (rank : Degree (atom 4 i (atom 3 a b)) r)
    (typed : Assignment.Admissible (names h) displayEnv)
    (majorGraph : Key.Graph (num 0) displayEnv
      (atom 4 i (atom 3 a b)) majorKey)
    (targetGraph : Key.Graph (num 0) displayEnv (atom 4 i b) targetKey)
    (positive : Windows.Source h p plan top majorKey)
    (negative : Windows.Source h s plan top targetKey)
    (selected : Patch.Universal chosen)
    (condition : Truncate.Read
      (WindowPatch.Terminal (Coded.Terminal z) h p plan top raised chosen)
      a displayEnv) : False := by
  obtain ⟨body,env,window,marked,_,admitted,atDegree,_,_,_,graph⟩ :=
    Windows.universalSource positive majorGraph rank
  obtain ⟨minorDegree,minorRank⟩ := KeyDegree.total (atom 4 i b)
  obtain ⟨other,otherEnv,otherWindow,otherMarked,_,otherAdmitted,
      _,_,_,_,otherGraph⟩ :=
    Windows.universalSource negative targetGraph minorRank
  have noValue := aliasedQuantifierFreeGuard source source marked
    otherMarked member wb fresh atDegree admitted typed otherAdmitted
    graph majorGraph targetGraph otherGraph joint
  exact noValue ((QuantifierFree.windowValue selected member).mp condition)

#print axioms QuantifierFree.readOrdinary
#print axioms QuantifierFree.windowValue
#print axioms AliasedMarkedDistribution.guardFalse
#print axioms aliasedQuantifierFreeGuard
#print axioms quantifierFreeWindowNegative
end LTF.RULES.RankTail
