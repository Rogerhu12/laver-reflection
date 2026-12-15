import LTF.RULES.RankTailWindowObstruction
import LTF.RULES.RankTailDistributionSourceExit

/-! The genuine negative-target branch is eliminated when its actual
source lies in the failed major's own window. In particular this
holds for a literal negative target at the displayed distribution
query, because that target is below the actual rule code.

A negative source supplied only in its lower-degree, larger window
does not satisfy this premise automatically. No such widening is
performed here. -/
namespace LTF.RULES.RankTail.LocalObstruction.Window
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound z raised chosen b : M}

private theorem First.noLocalExit {c e : M}
    (first : First (edited h p plan top raised chosen z) h plan top)
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (safe : ¬ Windows.Source h s plan top chosen)
    (typed : Assignment.Admissible (names h) e)
    (covered : ∀ j, lt j first.degree → ∀ window, Lookup plan j window →
      lt (pair c e) window) :
    ¬ (SignFault (edited h p plan top raised chosen z) p s first.degree e (S c) ∨
      Nonempty (LeastFault (edited h p plan top raised chosen z) e (S c) first.degree)) := by
  obtain ⟨u,left⟩ := RankSlice.clip p first.degree
  obtain ⟨v,right⟩ := RankSlice.clip s first.degree
  have signs := editedSigns (raised := raised) candidate source left right
    (.inl first.below) typed covered safe
  intro exit
  rcases exit with signed | packed
  · rcases signed with ⟨d,small,member,sign⟩
    rcases sign with positive | negative
    · exact positive.2 ((signs d small).1 (left.keeps member positive.1))
    · exact (signs d small).2 (right.keeps member negative.1) negative.2
  · rcases packed with ⟨fault⟩
    obtain ⟨window,atWindow⟩ := Diagonal.existsLookup plan fault.degree
    exact invalidAt
      (WindowPatch.terminalDefined (Coded.terminalDefined z) h p plan top raised chosen)
      fault.failed typed atWindow (covered fault.degree fault.below window atWindow)
      (first.earlier fault.degree fault.below)

/-- Every remaining premise is literal source/candidate data. The
actual low-row validity and actual slice signs are obtained from
First.earlier, Cover, and the unchanged candidate internally. -/
theorem First.negativeAtMajorWindow
    {seed n start bottom i a d key k negativeBody negativeEnv targetKey : M}
    (first : First (edited h p plan top raised chosen z) h plan top)
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (selected : Truncate.Universal chosen)
    (safe : ¬ Windows.Source h s plan top chosen)
    (wa : WF a) (wd : WF d) (fresh : Absent i a)
    (rank : Degree (atom 4 i (atom 3 a d)) first.degree)
    (head : Key.Graph (num 0) first.env (atom 4 i (atom 3 a d)) key)
    (origin : Windows.Source h p plan top key)
    (condition : Truncate.Read (edited h p plan top raised chosen z) a first.env)
    (negativeTyped : Assignment.Admissible (names h) negativeEnv)
    (negativeSmall : lt (pair (atom 4 k negativeBody) negativeEnv) first.window)
    (target : Key.Graph (num 0) first.env (atom 4 i d) targetKey)
    (negativeGraph : Key.Graph (num 0) negativeEnv (atom 4 k negativeBody) targetKey) :
    ¬ mark s (atom 4 k negativeBody) negativeEnv := by
  intro negative
  obtain ⟨body,env,actualWindow,marked,wf,typed,sourceRank,
    _,actualAt,point,graph⟩ := Windows.universalSource origin head rank
  have same : actualWindow = first.window := Diagonal.unique actualAt first.atWindow
  subst actualWindow
  have positive : lt (num 0) first.degree :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 16)) (universalDegreeLower rank)
  have qInside : le first.degree n := le_trans (.inl first.below) within
  have room : le first.window (S (add seed first.window)) :=
    le_trans (le_add_left seed first.window) (.inl (lt_succ_self _))
  have sourcePoint := lt_of_lt_of_le point room
  have negativePoint := lt_of_lt_of_le negativeSmall room
  have atZero := built.coverBelow positive qInside first.atWindow atBottom
  have predicate := WindowPatch.terminalDefined
    (Coded.terminalDefined z) h p plan top raised chosen
  have atomic (f : M) (_ : Assignment.Admissible (names h) f) :
      Truncate.AtomicAt (edited h p plan top raised chosen z) f :=
    WindowPatch.equality (Coded.terminalDefined z) selected (Coded.atomicAt z f)
  obtain ⟨value,sourceUpdate,negativeUpdate,domain,permitted,sourceNext,negativeNext,
    _,_,exit⟩ := distributionSourceExit predicate atZero.2 (le_trans atZero.1 large)
      source marked sourceRank typed sourcePoint graph wa wd fresh head
      negative negativeTyped negativePoint target negativeGraph atomic condition
  have binders := Patch.sameBinder target negativeGraph
  subst k
  have sourceCovered : ∀ j, lt j first.degree → ∀ window, Lookup plan j window →
      lt (pair body sourceUpdate) window := by
    intro j smaller window atWindow
    have cover := built.coverBelow smaller qInside first.atWindow atWindow
    exact (cover.2 i body negativeBody env negativeEnv sourcePoint negativePoint
      value permitted sourceUpdate negativeUpdate sourceNext negativeNext).2.1
  have negativeCovered : ∀ j, lt j first.degree → ∀ window, Lookup plan j window →
      lt (pair negativeBody negativeUpdate) window := by
    intro j smaller window atWindow
    have cover := built.coverBelow smaller qInside first.atWindow atWindow
    exact (cover.2 i body negativeBody env negativeEnv sourcePoint negativePoint
      value permitted sourceUpdate negativeUpdate sourceNext negativeNext).2.2
  exact exit.elim
    (first.noLocalExit candidate source safe
      (Assignment.preserves typed domain sourceNext.1) sourceCovered)
    (first.noLocalExit candidate source safe
      (Assignment.preserves negativeTyped domain negativeNext.1) negativeCovered)

/-- A displayed target's own literal point is already inside the
major window. No additional source-window hypothesis is required. -/
theorem First.displayedNegative
    {seed n start bottom i a d key : M}
    (first : First (edited h p plan top raised chosen z) h plan top)
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (selected : Truncate.Universal chosen)
    (safe : ¬ Windows.Source h s plan top chosen)
    (wa : WF a) (wd : WF d) (fresh : Absent i a)
    (rank : Degree (atom 4 i (atom 3 a d)) first.degree)
    (rowPoint : lt (pair (DistGeneral.code i a d) first.env) first.window)
    (head : Key.Graph (num 0) first.env (atom 4 i (atom 3 a d)) key)
    (origin : Windows.Source h p plan top key)
    (condition : Truncate.Read (edited h p plan top raised chosen z) a first.env) :
    ¬ mark s (atom 4 i d) first.env := by
  have smaller : lt (atom 4 i d) (DistGeneral.code i a d) :=
    lt_trans (Choice.rightSmall 3 a (atom 4 i d))
      (Choice.rightSmall 3 (atom 4 i (atom 3 a d)) (atom 3 a (atom 4 i d)))
  have point := MultiArchiveMax.pointSmall (.inl smaller) rowPoint
  obtain ⟨targetKey,target⟩ := Key.total first.env (atom 4 i d) (num 0)
  exact first.negativeAtMajorWindow candidate source built within atBottom large
    selected safe wa wd fresh rank head origin condition
    first.admitted point target target

#print axioms First.negativeAtMajorWindow
#print axioms First.displayedNegative
end LTF.RULES.RankTail.LocalObstruction.Window
