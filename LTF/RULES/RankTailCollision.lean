import LTF.RULES.RankTail
import LTF.RULES.PartialBound

/-! The universal collision step for strict rank support. Bounds for
the negative selector and both least updates are chosen before the
masks. The result contains only two actual lower-degree queries.
A lower-rank joint completion discharges their contradiction. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open RankSlice (Family Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {h r bound p s u v a b c e f i challenge otherChallenge key : M}

def witnessLimit (f b : M) := Tower.lim (S (S (add f b)))

theorem selectorSmall (selected : chart selector i b f c) :
    lt c (witnessLimit f b) :=
  ((Tower.eligible i b f c).mp selected).1

theorem nextValueDefined (e i : M) :
    Definable₂ (fun x z => Next e i x z) := by
  unfold Definable₂ Next Assignment.Change
  repeat' first
    | apply Assignment.dpLookup
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_all

theorem nextValueBound (e i limit : M) :
    ∃ k, ∀ x z, lt x limit → Next e i x z → lt z k :=
  CodeMap.partialBounded (nextValueDefined e i)
    (fun left right => Choice.nextUnique left right) limit

/-- The common point bound works for every negative-selector witness,
so a finite joint-query induction hypothesis can choose its challenge
before the particular negative response is exposed. -/
theorem queryBound (i a b e f : M) :
    ∃ bound, ∀ x, chart selector i b f x → ∀ left right,
      Next e i x left → Next f i x right →
        lt (pair a left) bound ∧ lt (pair b right) bound := by
  obtain ⟨l,lb⟩ := nextValueBound e i (witnessLimit f b)
  obtain ⟨q,qb⟩ := nextValueBound f i (witnessLimit f b)
  refine ⟨pair (S (add a b)) (add l q),?_⟩
  intro x selected left right first second
  have small := selectorSmall selected
  constructor
  · exact pair_lt_pair
      (lt_of_le_of_lt (le_add_right a b) (lt_succ_self _))
      (lt_of_lt_of_le (lb x left small first) (le_add_right l q))
  · exact pair_lt_pair
      (lt_of_le_of_lt (le_add_left a b) (lt_succ_self _))
      (lt_of_lt_of_le (qb x right small second) (le_add_left l q))

/-- Four literal slices are retained. Neither is assumed to be an
old Free.Mask or old Live. The two local tables may be projections
of one global key table; their queried bits must agree. -/
structure Queries (h r bound p s u v a b e f i : M) where
  witness : M
  leftEnv : M
  rightEnv : M
  bodyKey : M
  leftYes : M
  leftNo : M
  rightYes : M
  rightNo : M
  domain : names h witness
  selected : chart selector i b f witness
  leftNext : Next e i witness leftEnv
  rightNext : Next f i witness rightEnv
  leftAdmitted : Assignment.Admissible (names h) leftEnv
  rightAdmitted : Assignment.Admissible (names h) rightEnv
  leftSmall : lt (pair a leftEnv) bound
  rightSmall : lt (pair b rightEnv) bound
  leftMember : Family r a
  rightMember : Family r b
  leftGraph : Key.Graph (num 0) leftEnv a bodyKey
  rightGraph : Key.Graph (num 0) rightEnv b bodyKey
  positiveSlice : Slice p r leftYes
  negativeSlice : Slice s r leftNo
  otherPositiveSlice : Slice u r rightYes
  otherNegativeSlice : Slice v r rightNo
  positive : LocalForces leftYes leftNo a leftEnv True
  negative : LocalForces rightYes rightNo b rightEnv False

theorem reduce
    (bounded : ∀ x, chart selector i b f x → ∀ left right,
      Next e i x left → Next f i x right →
        lt (pair a left) bound ∧ lt (pair b right) bound)
    (large : le (witnessLimit f b) challenge)
    (leftMask : Mask h challenge p s) (rightMask : Mask h otherChallenge u v)
    (leftAdmitted : Assignment.Admissible (names h) e)
    (rightAdmitted : Assignment.Admissible (names h) f)
    (positive : mark p (atom 4 i a) e) (negative : mark v (atom 4 i b) f)
    (leftGraph : Key.Graph (num 0) e (atom 4 i a) key)
    (rightGraph : Key.Graph (num 0) f (atom 4 i b) key)
    (degree : Degree (atom 4 i a) r) :
    Nonempty (Queries h r bound p s u v a b e f i) := by
  have wa := leftMask.formed (.inl positive)
  have wb := rightMask.formed (.inr negative)
  have bodyWF := NormImages.wfAll wa
  have otherWF := NormImages.wfAll wb
  obtain ⟨rank,rightDegree⟩ := KeyDegree.total (atom 4 i b)
  have equalRank := Key.measureCoincide wa leftGraph rightGraph degree rightDegree
  rw [← equalRank] at rightDegree
  have deny := ((rightMask (atom 4 i b) f (.inr negative)).2.2.2
    i b r rfl rightDegree).2 negative
  obtain ⟨x,domain,selected,right,nextRight,denied⟩ := deny
  have small : lt x challenge := lt_of_lt_of_le (selectorSmall selected) large
  obtain ⟨left,nextLeft,affirmed⟩ :=
    ((leftMask (atom 4 i a) e (.inl positive)).2.2.2
      i a r rfl degree).1 positive x (.inl small) domain
  obtain ⟨lp,ls,leftSlice,leftNoSlice,yes⟩ := affirmed
  obtain ⟨rp,rs,rightSlice,rightNoSlice,no⟩ := denied
  obtain ⟨leftRank,leftDegree⟩ := KeyDegree.total a
  obtain ⟨bodyRank,bodyDegree⟩ := KeyDegree.total b
  have memberLeft : Family r a :=
    ⟨bodyWF,leftRank,leftDegree,KeyDegree.forallBody bodyWF degree leftDegree⟩
  have memberRight : Family r b :=
    ⟨otherWF,bodyRank,bodyDegree,KeyDegree.forallBody otherWF rightDegree bodyDegree⟩
  have points := bounded x selected left right nextLeft nextRight
  obtain ⟨scope,protectedKey,rfl,adds,leftBody⟩ := leftGraph.all
  obtain ⟨b',scope',shape,adds',rightBody⟩ := rightGraph.outputAll
  have equalBody : b = b' :=
    (pair_inj (pair_inj (pair_inj shape).2).2).1
  subst b'
  have moved := rightBody.changeScope (fun q => (adds' q).trans (adds q).symm)
  obtain ⟨firstKey,firstGraph⟩ := Key.total left a (num 0)
  obtain ⟨secondKey,secondGraph⟩ := Key.total right b (num 0)
  have same := Key.release bodyWF adds nextLeft.1 nextRight.1
    leftBody moved firstGraph secondGraph
  exact ⟨{
    witness := x
    leftEnv := left
    rightEnv := right
    bodyKey := firstKey
    leftYes := lp
    leftNo := ls
    rightYes := rp
    rightNo := rs
    domain := domain
    selected := selected
    leftNext := nextLeft
    rightNext := nextRight
    leftAdmitted := Assignment.preserves leftAdmitted domain nextLeft.1
    rightAdmitted := Assignment.preserves rightAdmitted domain nextRight.1
    leftSmall := points.1
    rightSmall := points.2
    leftMember := memberLeft
    rightMember := memberRight
    leftGraph := firstGraph
    rightGraph := same.symm ▸ secondGraph
    positiveSlice := leftSlice
    negativeSlice := leftNoSlice
    otherPositiveSlice := rightSlice
    otherNegativeSlice := rightNoSlice
    positive := yes
    negative := no
  }⟩

theorem Queries.conflict (queries : Queries h r bound p s u v a b e f i)
    (joint : ∃ left right,
      CheckedTables.Family queries.leftYes queries.leftNo queries.leftEnv (S a) left ∧
      CheckedTables.Family queries.rightYes queries.rightNo queries.rightEnv (S b) right ∧
      (bit left a ↔ bit right b)) : False := by
  obtain ⟨left,right,leftTable,rightTable,matching⟩ := joint
  exact (queries.negative right rightTable).mp
    (matching.mp ((queries.positive left leftTable).mpr trivial))

#print axioms nextValueBound
#print axioms queryBound
#print axioms reduce
#print axioms Queries.conflict
end LTF.RULES.RankTail
