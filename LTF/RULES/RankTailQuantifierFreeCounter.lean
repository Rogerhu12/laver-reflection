import LTF.RULES.RankTailQuantifierFreePattern
import LTF.RULES.RankTailOrdinalReplica
import LTF.RULES.RankTailWindowEscapeZero

/-! Actual small counters for internally quantifier-free bodies at
height zero. A name beyond the displayed selector is replaced by a
genuine bottom-domain name with the same atomic diagram over every
register value. The whole body is preserved, and the replacement
satisfies both components of the original selector. -/
namespace LTF.RULES.RankTail.QuantifierFree
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next chart)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {c e f i x : M}

/-- This is a new actual value and a new actual least update.
Neither a false universal bit nor a small-witness assumption is used. -/
theorem smallCounterAtZero (predicate : Definable P) (member : Form c)
    (admitted : Assignment.Admissible (names (num 0)) e)
    (domain : names (num 0) x) (next : Next e i x f)
    (unselected : ¬ chart selector i c e x)
    (atomic : ∀ env, Truncate.AtomicAt P env)
    (membership : ∀ env, MembershipAt P env)
    (denied : ¬ Truncate.Read P c f) :
    ∃ value updated, names (num 0) value ∧ Next e i value updated ∧
      ¬ Truncate.Read P c updated ∧ chart selector i c e value := by
  let bound := S (S (add e c))
  have large : le (Tower.lim bound) x :=
    LocalObstruction.Window.selectorGapAtZero domain unselected
  obtain ⟨value,typed,above,small,oldSelf,newSelf,diagram⟩ :=
    BoundedNames.smallDiagram domain large
  obtain ⟨updated,newNext⟩ := Choice.nextExists e i value
  have oldAbove : lt bound x := lt_of_lt_of_le (Tower.lt_lim bound) large
  have firstAbsent : ∀ name, ¬ Lookup e name x := by
    intro name read
    exact lt_asymm (Scope.smallLabel c read) oldAbove
  have secondAbsent : ∀ name, ¬ Lookup e name value := by
    intro name read
    exact lt_asymm (Scope.smallLabel c read) above
  have outgoing : ∀ name old, Lookup e name old →
      (Names.mem x old ↔ Names.mem value old) := by
    intro name old read
    exact (diagram old (Scope.smallLabel c read) (admitted name old read)).2.1.symm
  have incoming : ∀ name old, Lookup e name old →
      (Names.mem old x ↔ Names.mem old value) := by
    intro name old read
    exact (diagram old (Scope.smallLabel c read) (admitted name old read)).1.symm
  have same := updateRead predicate member next.1 newNext.1 firstAbsent secondAbsent
    (iff_of_false oldSelf newSelf) outgoing incoming
    (atomic f) (atomic updated) (membership f) (membership updated)
  have allowed : chart selector i c e value :=
    (LocalObstruction.Window.selectorAtZero typed).mpr small
  exact ⟨value,updated,typed,newNext,fun yes => denied (same.mpr yes),allowed⟩

#print axioms smallCounterAtZero
end LTF.RULES.RankTail.QuantifierFree

namespace LTF.RULES.RankTail.LocalObstruction.Window
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {p s plan top bound z raised chosen b : M}

/-- A quantifier-free target at height zero cannot have a genuine
negative source in any lower window of this actual configuration.
The guard may contain arbitrary quantifiers. The proof constructs
and consumes a new permitted counter, without Joint or Live. -/
theorem First.quantifierFreeTargetAtZero
    {seed n start bottom i a d key targetKey : M}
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
    (target : Key.Graph (num 0) first.env (atom 4 i d) targetKey) :
    ¬ Windows.Source (num 0) s plan top targetKey := by
  intro negative
  have wd := QuantifierFree.formed quantifierFree
  obtain ⟨value,updated,domain,_,next,denied,unselected,_⟩ :=
    first.escapingCounter candidate source built within atBottom large selected safe
      wa wd fresh rank rowPoint head positive condition target negative
  have predicate := WindowPatch.terminalDefined
    (Coded.terminalDefined z) (num 0) p plan top raised chosen
  have atomic (env : M) :
      Truncate.AtomicAt (edited (num 0) p plan top raised chosen z) env :=
    WindowPatch.equality (Coded.terminalDefined z) selected (Coded.atomicAt z env)
  have membership (env : M) :
      QuantifierFree.MembershipAt (edited (num 0) p plan top raised chosen z) env :=
    QuantifierFree.windowMembership selected
  obtain ⟨newValue,newUpdate,newDomain,newNext,newDenied,allowed⟩ :=
    QuantifierFree.smallCounterAtZero predicate quantifierFree
      first.admitted domain next unselected atomic membership denied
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

#print axioms First.quantifierFreeTargetAtZero
end LTF.RULES.RankTail.LocalObstruction.Window
