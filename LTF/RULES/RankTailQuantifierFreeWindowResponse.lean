import LTF.RULES.RankTailQuantifierFreeCounter
import LTF.RULES.RankTailEditedCounter

/-! The quantifier-free body of a displayed fresh distribution is
true at every actual bottom-domain update in this window configuration.
An arbitrary actual counter is either already permitted or can be
replaced by the small atomic-diagram counter. No negative mark is
needed for this response theorem. -/
namespace LTF.RULES.RankTail.LocalObstruction.Window
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next chart)
open Tower (names selector)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {p s plan top bound z raised chosen b : M}

/-- A genuine positive source and the same fresh true guard answer
all actual values. The target is not assumed true, and an arbitrary
false universal bit is not used as a source of this body's counter. -/
theorem First.quantifierFreeResponseAtZero
    {seed n start bottom i a d key value updated : M}
    (first : First (edited (num 0) p plan top raised chosen z) (num 0) plan top)
    (candidate : Coded.Candidate (num 0) p s plan top bound z)
    (source : Mask (num 0) b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (selected : Truncate.Universal chosen)
    (safe : ¬ Windows.Source (num 0) s plan top chosen)
    (wa : WF a) (quantifierFree : QuantifierFree.Form d) (fresh : Absent i a)
    (rank : Degree (atom 4 i (atom 3 a d)) first.degree)
    (rowPoint : lt (pair (DistGeneral.code i a d) first.env) first.window)
    (head : Key.Graph (num 0) first.env (atom 4 i (atom 3 a d)) key)
    (positive : Windows.Source (num 0) p plan top key)
    (condition : Truncate.Read (edited (num 0) p plan top raised chosen z) a first.env)
    (domain : names (num 0) value) (next : Next first.env i value updated) :
    Truncate.Read (edited (num 0) p plan top raised chosen z) d updated := by
  apply Classical.byContradiction
  intro denied
  have predicate := WindowPatch.terminalDefined
    (Coded.terminalDefined z) (num 0) p plan top raised chosen
  have atomic (env : M) :
      Truncate.AtomicAt (edited (num 0) p plan top raised chosen z) env :=
    WindowPatch.equality (Coded.terminalDefined z) selected (Coded.atomicAt z env)
  have membership (env : M) :
      QuantifierFree.MembershipAt (edited (num 0) p plan top raised chosen z) env :=
    QuantifierFree.windowMembership selected
  have permitted : ∃ newValue newUpdate, names (num 0) newValue ∧
      Next first.env i newValue newUpdate ∧
      ¬ Truncate.Read (edited (num 0) p plan top raised chosen z) d newUpdate ∧
      chart selector i d first.env newValue := by
    by_cases allowed : chart selector i d first.env value
    · exact ⟨value,updated,domain,next,denied,allowed⟩
    · exact QuantifierFree.smallCounterAtZero predicate quantifierFree
        first.admitted domain next allowed atomic membership denied
  obtain ⟨newValue,newUpdate,newDomain,newNext,newDenied,allowed⟩ := permitted
  have smaller : lt (atom 4 i d) (DistGeneral.code i a d) :=
    lt_trans (Choice.rightSmall 3 a (atom 4 i d))
      (Choice.rightSmall 3 (atom 4 i (atom 3 a d)) (atom 3 a (atom 4 i d)))
  have point := MultiArchiveMax.pointSmall (.inl smaller) rowPoint
  obtain ⟨body,env,sourceUpdate,formed,sourceGraph,sourceNext,yes⟩ :=
    sourceAtSelector candidate source built within atBottom large selected safe
      first.earlier first.atWindow positive head rank point newDomain allowed
  obtain ⟨released,sourceBody,majorBody⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads formed sourceGraph head sourceNext newNext
  have implication : Truncate.Read (edited (num 0) p plan top raised chosen z)
      (atom 3 a d) newUpdate :=
    (Truncate.readAt majorBody).mpr ((Truncate.readAt sourceBody).mp yes)
  have conditionAtUpdate := (Truncate.fresh wa fresh newNext.1).mp condition
  exact newDenied ((Truncate.implication predicate a d newUpdate).mp
    implication conditionAtUpdate)

/-- The existing finite-exit counter has exactly the actual data
needed above. Its numeric value bound is retained by that producer
but is not needed to eliminate this quantifier-free endpoint. -/
theorem First.excludeQuantifierFreeCounterAtZero
    {seed n start bottom i a d key values : M}
    (first : First (edited (num 0) p plan top raised chosen z) (num 0) plan top)
    (candidate : Coded.Candidate (num 0) p s plan top bound z)
    (source : Mask (num 0) b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (selected : Truncate.Universal chosen)
    (safe : ¬ Windows.Source (num 0) s plan top chosen)
    (wa : WF a) (quantifierFree : QuantifierFree.Form d) (fresh : Absent i a)
    (rank : Degree (atom 4 i (atom 3 a d)) first.degree)
    (rowPoint : lt (pair (DistGeneral.code i a d) first.env) first.window)
    (head : Key.Graph (num 0) first.env (atom 4 i (atom 3 a d)) key)
    (positive : Windows.Source (num 0) p plan top key)
    (condition : Truncate.Read (edited (num 0) p plan top raised chosen z) a first.env)
    (counter : FiniteTests.Counter (edited (num 0) p plan top raised chosen z)
      (num 0) values i first.env d) : False := by
  obtain ⟨value,updated,_,domain,next,denied⟩ := counter
  exact denied (first.quantifierFreeResponseAtZero candidate source built within
    atBottom large selected safe wa quantifierFree fresh rank rowPoint head positive
    condition domain next)

/-- The original unrestricted Best is used only to produce the
real finite counter below the patch degree. The preceding response
then eliminates that counter in the same edited reading. In
particular no genuine negative-source assumption remains. -/
theorem First.quantifierFreeTargetBelowPatchAtZero
    {seed n start bottom root rootEnv i a d key r rows nodes points : M}
    (first : First (edited (num 0) p plan top raised chosen z) (num 0) plan top)
    (best : Coded.Best (num 0) p s plan top bound z)
    (source : Mask (num 0) b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (rootWF : WF root) (rootRank : Degree root raised)
    (rootGraph : Key.Graph (num 0) rootEnv root chosen)
    (higher : lt raised first.degree)
    (selected : Truncate.Universal chosen)
    (safe : ¬ Windows.Source (num 0) s plan top chosen)
    (wa : WF a) (quantifierFree : QuantifierFree.Form d) (fresh : Absent i a)
    (rank : Degree (atom 4 i (atom 3 a d)) first.degree)
    (rowPoint : lt (pair (DistGeneral.code i a d) first.env) first.window)
    (head : Key.Graph (num 0) first.env (atom 4 i (atom 3 a d)) key)
    (positive : Windows.Source (num 0) p plan top key)
    (condition : Truncate.Read (edited (num 0) p plan top raised chosen z) a first.env)
    (targetRank : Degree (atom 4 i d) r) (inside : le r raised) :
    Truncate.Read (edited (num 0) p plan top raised chosen z)
      (atom 4 i d) first.env := by
  apply Classical.byContradiction
  intro denied
  obtain ⟨targetKey,targetGraph⟩ := Key.total first.env (atom 4 i d) (num 0)
  have smaller : lt (atom 4 i d) (DistGeneral.code i a d) :=
    lt_trans (Choice.rightSmall 3 a (atom 4 i d))
      (Choice.rightSmall 3 (atom 4 i (atom 3 a d)) (atom 3 a (atom 4 i d)))
  have point : lt (pair (atom 4 i d) first.env) bottom :=
    lt_of_lt_of_le (MultiArchiveMax.pointSmall (.inl smaller) rowPoint)
      (built.belowFirst (le_trans (.inl first.below) within) first.atWindow atBottom)
  have counter := FiniteExit.falseBelowPatch first best source built within atBottom
    keys catalog budget rootWF rootRank rootGraph higher
    (QuantifierFree.formed quantifierFree) targetRank inside targetGraph point denied
  exact first.excludeQuantifierFreeCounterAtZero best.member source built within
    atBottom large selected safe wa quantifierFree fresh rank rowPoint head positive
    condition counter

#print axioms First.quantifierFreeTargetBelowPatchAtZero
#print axioms First.quantifierFreeResponseAtZero
#print axioms First.excludeQuantifierFreeCounterAtZero
end LTF.RULES.RankTail.LocalObstruction.Window
