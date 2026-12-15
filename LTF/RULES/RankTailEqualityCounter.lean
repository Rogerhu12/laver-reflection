import LTF.RULES.RankTailWindowEscape
import LTF.RULES.RankTailAtomicPrefix
import LTF.RULES.SelectorTransport

/-! A genuine small counter for Boolean combinations of equality
atoms. Hull 8 is an existing internal Boolean certificate: equality
has degree 7, whereas membership has degree 14 and a universal root
has degree at least 16.

A value absent from every original register has the same equality
type as a small fresh ordinal label. Replacing the actual escaping
counter by that label preserves the whole Boolean body, and the new
value is permitted by the original displayed selector. -/
namespace LTF.RULES.RankTail.EqualityCounter
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {c e f g i x y : M}

def fresh (e : M) := Names.ord (num 0) (S e)

theorem freshDomain (e h : M) : names h (fresh e) :=
  Names.finite_dom (S e) h

theorem lookupBound {name value : M} (read : Lookup e name value) :
    le value (S e) := by
  by_cases present : Gets e name value
  · obtain ⟨tail,_,drop⟩ := present
    have small : lt value e :=
      lt_of_lt_of_le (fst_lt_pair value tail) (lt_succ.mp drop.2.1)
    exact .inl (lt_trans small (lt_succ_self e))
  · rw [(read present).2,numeral 0]
    exact SelectorTransport.successorMono (zero_le e)

theorem freshAbsent (e name : M) : ¬ Lookup e name (fresh e) := by
  intro read
  have large : lt (S e) (fresh e) := by
    rw [fresh,Names.numeral_label]
    exact snd_lt_pair _ _
  exact not_lt_of_le (lookupBound read) large

/-- Both selector components are proved: the numerical cap, and
membership at every height, using the same fresh ordinal label. -/
theorem freshSelected (e i body : M) :
    chart selector i body e (fresh e) := by
  let limit := S (S (add e body))
  have inside : le e limit :=
    le_trans (le_add_right e body)
      (.inl (lt_trans (lt_succ_self _) (lt_succ_self _)))
  have right : le (S e) (S (S limit)) :=
    le_trans (SelectorTransport.successorMono inside)
      (.inl (lt_succ_self _))
  have bound : le (fresh e) (Tower.cap limit) := by
    rw [fresh,Names.numeral_label]
    exact SelectorTransport.pairMono (zero_le _) right
  apply (Tower.eligible i body e (fresh e)).mpr
  exact ⟨lt_of_le_of_lt bound (Tower.lt_cap (Tower.cap limit)),
    fun height _ => freshDomain e height⟩

/-- Two values absent from all old registers give identical
equality atoms after changing the same coordinate. -/
theorem updateAtoms
    (left : Assignment.Change e i x f) (right : Assignment.Change e i y g)
    (firstAbsent : ∀ name, ¬ Lookup e name x)
    (secondAbsent : ∀ name, ¬ Lookup e name y)
    (firstAtomic : Truncate.AtomicAt P f) (secondAtomic : Truncate.AtomicAt P g) :
    ∀ a b, Truncate.Read P (atom 0 a b) f ↔ Truncate.Read P (atom 0 a b) g := by
  intro a b
  by_cases atFirst : a = i
  · subst a
    by_cases atSecond : b = i
    · subst b
      have reflexive : (x = x ↔ y = y) := iff_of_true rfl rfl
      exact (firstAtomic i i x x left.1 left.1).trans
        (reflexive.trans (secondAtomic i i y y right.1 right.1).symm)
    · obtain ⟨value,read⟩ := Diagonal.existsLookup e b
      have firstNe : x ≠ value := by
        intro equal
        subst value
        exact firstAbsent b read
      have secondNe : y ≠ value := by
        intro equal
        subst value
        exact secondAbsent b read
      exact (firstAtomic i b x value left.1 (left.2 b atSecond value read)).trans
        ((iff_of_false firstNe secondNe).trans
          (secondAtomic i b y value right.1 (right.2 b atSecond value read)).symm)
  · by_cases atSecond : b = i
    · subst b
      obtain ⟨value,read⟩ := Diagonal.existsLookup e a
      have firstNe : value ≠ x := by
        intro equal
        subst value
        exact firstAbsent a read
      have secondNe : value ≠ y := by
        intro equal
        subst value
        exact secondAbsent a read
      exact (firstAtomic a i value x (left.2 a atFirst value read) left.1).trans
        ((iff_of_false firstNe secondNe).trans
          (secondAtomic a i value y (right.2 a atFirst value read) right.1).symm)
    · obtain ⟨one,first⟩ := Diagonal.existsLookup e a
      obtain ⟨two,second⟩ := Diagonal.existsLookup e b
      exact (firstAtomic a b one two
        (left.2 a atFirst one first) (left.2 b atSecond two second)).trans
        (secondAtomic a b one two
          (right.2 a atFirst one first) (right.2 b atSecond two second)).symm

/-- The equality certificate may have an internally nonstandard
Boolean shape. The induction is on its actual PA code. -/
theorem equalityRead (predicate : Definable P)
    (atoms : ∀ a b,
      Truncate.Read P (atom 0 a b) f ↔ Truncate.Read P (atom 0 a b) g)
    (member : RankBoolean.Hull (num 8) c) :
    Truncate.Read P c f ↔ Truncate.Read P c g := by
  let R := fun d : M => RankBoolean.Hull (num 8) d →
    (Truncate.Read P d f ↔ Truncate.Read P d g)
  have dp : Definable R := by
    unfold Definable R
    exact dp_imp (app₁ (RankBoolean.defined (num 8)) (dt_var 0))
      (dp_iff
        (app₂ (Truncate.defined predicate) (dt_var 0) (dt_const f))
        (app₂ (Truncate.defined predicate) (dt_var 0) (dt_const g)))
  suffices R c from this member
  apply strong_induction_on c dp
  intro d ih member
  obtain ⟨a,b,shape⟩ := RawTree.wfCases (RankBoolean.formed member)
  rcases shape with rfl | rfl | ⟨rfl,wa⟩ | ⟨rfl,wa,wb⟩ | ⟨rfl,wb⟩
  · exact atoms a b
  · obtain ⟨_,degree,rank,small⟩ :=
      RankBoolean.leafFamily member ⟨a,b,.inr (.inl rfl)⟩
    have same : degree = num 14 :=
      KeyDegree.unique rank (AtomicPrefix.membershipDegree a b)
    rw [same] at small
    have impossible : (14 : Nat) < 8 := num_lt.mp small
    omega
  · have child := RankBoolean.negative member
    exact (Truncate.negation predicate a f).trans
      ((not_congr (ih a (Choice.negSmall a) child)).trans
        (Truncate.negation predicate a g).symm)
  · have children := RankBoolean.implication member
    exact (Truncate.implication predicate a b f).trans
      ((imp_congr
        (ih a (Choice.leftSmall 3 a b) children.1)
        (ih b (Choice.rightSmall 3 a b) children.2)).trans
        (Truncate.implication predicate a b g).symm)
  · obtain ⟨_,degree,rank,small⟩ :=
      RankBoolean.leafFamily member ⟨a,b,.inr (.inr rfl)⟩
    have lower : le (num 8 : M) degree :=
      le_trans (.inl (num_lt.mpr (by decide : 8 < 16))) (universalDegreeLower rank)
    exact (lt_irrefl (num 8) (lt_of_le_of_lt lower small)).elim

/-- Replace the actual unnamed counter by the fixed small fresh
ordinal, preserving the complete equality-Boolean body's false
value. The returned Next and selector are both actual relations. -/
theorem smallCounter (predicate : Definable P)
    (member : RankBoolean.Hull (num 8) c)
    (next : Next e i x f)
    (unnamed : ∀ name, ¬ Lookup e name x)
    (atomic : ∀ env, Truncate.AtomicAt P env)
    (denied : ¬ Truncate.Read P c f) :
    ∃ updated, Next e i (fresh e) updated ∧
      ¬ Truncate.Read P c updated ∧ chart selector i c e (fresh e) := by
  obtain ⟨updated,second⟩ := Choice.nextExists e i (fresh e)
  have atoms := updateAtoms next.1 second.1 unnamed (freshAbsent e)
    (atomic f) (atomic updated)
  have same := equalityRead predicate atoms member
  exact ⟨updated,second,fun yes => denied (same.mpr yes),freshSelected e i c⟩

#print axioms freshAbsent
#print axioms freshSelected
#print axioms equalityRead
#print axioms smallCounter
end LTF.RULES.RankTail.EqualityCounter

namespace LTF.RULES.RankTail.LocalObstruction.Window
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound z raised chosen b : M}

/-- An equality-Boolean target cannot have a genuine negative
source alias in any lower window. The fresh guard is arbitrary WF.
The proof constructs a new permitted counter value; it neither
assumes Joint nor promotes the guard to a positive source. -/
theorem First.equalityTarget
    {seed n start bottom i a d key targetKey : M}
    (first : First (edited h p plan top raised chosen z) h plan top)
    (candidate : Coded.Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (selected : Truncate.Universal chosen)
    (safe : ¬ Windows.Source h s plan top chosen)
    (wa : WF a) (equality : RankBoolean.Hull (num 8) d) (fresh : Absent i a)
    (rank : Degree (atom 4 i (atom 3 a d)) first.degree)
    (rowPoint : lt (pair (DistGeneral.code i a d) first.env) first.window)
    (head : Key.Graph (num 0) first.env (atom 4 i (atom 3 a d)) key)
    (positive : Windows.Source h p plan top key)
    (condition : Truncate.Read (edited h p plan top raised chosen z) a first.env)
    (target : Key.Graph (num 0) first.env (atom 4 i d) targetKey) :
    ¬ Windows.Source h s plan top targetKey := by
  intro negative
  have wd := RankBoolean.formed equality
  obtain ⟨value,updated,domain,_,next,denied,_,unnamed⟩ :=
    first.escapingCounter candidate source built within atBottom large selected safe
      wa wd fresh rank rowPoint head positive condition target negative
  have predicate := WindowPatch.terminalDefined
    (Coded.terminalDefined z) h p plan top raised chosen
  have atomic (env : M) : Truncate.AtomicAt (edited h p plan top raised chosen z) env :=
    WindowPatch.equality (Coded.terminalDefined z) selected (Coded.atomicAt z env)
  obtain ⟨newUpdate,newNext,newDenied,allowed⟩ :=
    EqualityCounter.smallCounter predicate equality next unnamed atomic denied
  have smaller : lt (atom 4 i d) (DistGeneral.code i a d) :=
    lt_trans (Choice.rightSmall 3 a (atom 4 i d))
      (Choice.rightSmall 3 (atom 4 i (atom 3 a d)) (atom 3 a (atom 4 i d)))
  have point := MultiArchiveMax.pointSmall (.inl smaller) rowPoint
  have newDomain : names h (EqualityCounter.fresh first.env) :=
    EqualityCounter.freshDomain first.env h
  obtain ⟨body,env,sourceUpdate,formed,sourceGraph,sourceNext,yes⟩ :=
    sourceAtSelector candidate source built within atBottom large selected safe
      first.earlier first.atWindow positive head rank point newDomain allowed
  obtain ⟨released,sourceBody,majorBody⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads formed sourceGraph head sourceNext newNext
  have implication : Truncate.Read (edited h p plan top raised chosen z)
      (atom 3 a d) newUpdate :=
    (Truncate.readAt majorBody).mpr ((Truncate.readAt sourceBody).mp yes)
  have conditionAtUpdate := (Truncate.fresh wa fresh newNext.1).mp condition
  exact newDenied ((Truncate.implication predicate a d newUpdate).mp
    implication conditionAtUpdate)

#print axioms First.equalityTarget
end LTF.RULES.RankTail.LocalObstruction.Window
