import LTF.RULES.RankTailSeedClauses
import LTF.RULES.RankTailFinitePrefixTests

/-! All owned original-source rows in one actual extension table.
Only the old bottom observations are compared with the old Best.
A fresh code of this same table is used for the initial transport;
the old candidate and its priority observations are unchanged. -/
namespace LTF.RULES.RankTail.SeedClauses
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {h oldP oldS p s plan top bound z planSeed n start bottom rows nodes points
  challenge u v table original code : M}

/-- A false actual distribution tail gives a false right child at
the original source point. This is the only old-candidate reading
needed to start its finite exit. The initial guard is an actual
table bit, and is transferred using a code of that same table. -/
theorem distributionAtPrefix {i body originEnv a b env key degree : M}
    (best : Coded.Best h oldP oldS plan top bound z)
    (built : Windows.Plan (Windows.Cover planSeed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (source : Mask h challenge p s)
    (negativeKeep : ∀ c e, mark oldS c e → mark s c e)
    (large : le (prefixWitnessLimit nodes) challenge)
    (left : RankSlice.Slice p top u) (right : RankSlice.Slice s top v)
    (joint : GlobalFiniteTable h u v points table)
    (atoms : Coded.TableAtoms h points table)
    (oldReading : FiniteTableTests.Agrees (Coded.Terminal z) h bottom table)
    (newReading : FiniteTableTests.Agrees (Coded.Terminal code) h nodes table)
    (marked : mark p (atom 4 i body) originEnv)
    (rank : Degree (atom 4 i body) degree) (rankRoom : le degree top)
    (typedSource : Assignment.Admissible (names h) originEnv)
    (sourcePoint : lt (pair (atom 4 i body) originEnv) bottom)
    (row : FiniteCut.At rows (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env)
    (wa : WF a) (wb : WF b) (fresh : Absent i a)
    (typed : Assignment.Admissible (names h) env)
    (root : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (aliasHead : Key.Graph (num 0) env (atom 4 i (atom 3 a b)) key) :
    mark table (atom 3 a (atom 4 i b)) env := by
  apply Classical.byContradiction
  intro failed
  have tailPoint := budget.tailPoint row
  have noArrow : ¬ (mark table a env → mark table (atom 4 i b) env) :=
    fun yes => failed ((ConditionalResponses.tableImplication joint typed tailPoint).mpr yes)
  have condition : mark table a env := by
    apply Classical.byContradiction
    exact fun no => noArrow (fun yes => (no yes).elim)
  have denied : ¬ mark table (atom 4 i b) env :=
    fun yes => noArrow (fun _ => yes)
  have formed : WF body := NormImages.wfAll (source.formed (.inl marked))
  obtain ⟨leftBody,child,targetKey,shape,rootTarget,aliasTarget⟩ :=
    Conditional.rightHead root aliasHead
  have children : WF leftBody ∧ WF child :=
    DistFresh.wfImpChildren (shape ▸ formed)
  have shorter : lt child body := by
    rw [shape]
    exact Choice.rightSmall 3 leftBody child
  obtain ⟨targetDegree,targetRank⟩ := KeyDegree.total (atom 4 i child)
  have atParent : Degree (atom 4 i (atom 3 leftBody child)) degree := shape ▸ rank
  have belowParent : lt targetDegree degree := DistRank.targetBelow atParent targetRank
  have belowTop : lt targetDegree top := lt_of_lt_of_le belowParent rankRoom
  have childPoint : lt (pair (atom 4 i child) originEnv) bottom :=
    MultiArchiveMax.pointSmall (le_of_lt (Conditional.headSmall i shorter)) sourcePoint
  have childRoom : lt (pair (atom 4 i child) originEnv) points :=
    lt_of_lt_of_le childPoint (le_trans budget.1 budget.2.1)
  have aliasTargetPoint : lt (pair (atom 4 i b) env) points :=
    MultiArchiveMax.pointSmall
      (le_of_lt (Choice.rightSmall 3 a (atom 4 i b))) tailPoint
  have childDenied : ¬ Read (Coded.Terminal z) (atom 4 i child) originEnv := by
    intro yes
    have observed := (oldReading _ _ (RawTree.wfAllIntro i children.2)
      typedSource childPoint).mp yes
    exact denied ((joint.2 (atom 4 i child) originEnv (atom 4 i b) env targetKey
      childRoom aliasTargetPoint (RawTree.wfAllIntro i children.2)
      (RawTree.wfAllIntro i wb) typedSource typed rootTarget aliasTarget).mp observed)
  have childCounter := FinitePrefixTests.fromFalse best built within first keys
    catalog budget source negativeKeep left right joint atoms oldReading
    typedSource children.2 targetRank belowTop (le_of_lt belowTop)
    rootTarget childPoint childDenied
  have conditionPoint : lt (pair a env) nodes :=
    MultiArchiveMax.pointSmall
      (le_of_lt (Choice.leftSmall 3 a (atom 4 i b)))
      ((budget.2.2.1 _ _ _ row).2)
  have conditionCode : Read (Coded.Terminal code) a env :=
    (newReading a env wa typed conditionPoint).mpr condition
  have edge : FiniteTests.Step (Coded.Terminal code) h rows i originEnv body child :=
    ⟨leftBody,a,b,env,key,shape,children.1,children.2,row,
      wa,wb,fresh,typed,root,aliasHead,conditionCode⟩
  obtain ⟨value,updated,below,domain,next,no⟩ :=
    FiniteTableTests.stepCounter budget joint newReading typedSource
      (budget.sourcePoint sourcePoint) edge childCounter
  have query := budget.allUpdates i body originEnv value updated
    (budget.sourcePoint sourcePoint) below next
  obtain ⟨actual,actualNext,forced⟩ :=
    ((source (atom 4 i body) originEnv (.inl marked)).2.2.2
      i body degree rfl rank).1 marked value
        (.inl (lt_of_lt_of_le below large)) domain
  have same : actual = updated := Choice.nextUnique actualNext next
  subst actual
  exact no ((joint.forces (Assignment.preserves typedSource domain next.1) query
    (FiniteMarked.TailForces.onHigher forced rankRoom left right)).mpr trivial)

/-- One actual table satisfies every owned instantiation,
distribution and self tail. The single temporary code is obtained
from that table and is shared by all rows; old Best is never changed. -/
theorem allAtPrefix
    (best : Coded.Best h oldP oldS plan top bound z)
    (built : Windows.Plan (Windows.Cover planSeed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (source : Mask h challenge p s)
    (negativeKeep : ∀ c e, mark oldS c e → mark s c e)
    (large : le (prefixWitnessLimit nodes) challenge)
    (left : RankSlice.Slice p top u) (right : RankSlice.Slice s top v)
    (joint : GlobalFiniteTable h u v points table)
    (atoms : Coded.TableAtoms h points table)
    (oldReading : FiniteTableTests.Agrees (Coded.Terminal z) h bottom table)
    (kept : ∀ c e, mark original c e → mark p c e)
    (originalRoom : le original bottom)
    (ranks : ∀ c e, mark original c e →
      ∃ degree, Degree c degree ∧ le degree top) :
    Tails (mark table) h original rows := by
  obtain ⟨newBound,code,small,matching⟩ := Coded.encodeTable joint atoms
  have newReading : FiniteTableTests.Agrees (Coded.Terminal code) h nodes table :=
    fun c e wf typed small =>
      matching c e wf typed (lt_of_lt_of_le small budget.2.1)
  intro i body originEnv head tail env key marked formed typedSource
    row typed root aliasHead
  obtain ⟨degree,rank,rankRoom⟩ := ranks _ _ marked
  have sourcePoint : lt (pair (atom 4 i body) originEnv) bottom :=
    lt_of_lt_of_le (Names.bit_lt marked) originalRoom
  have direct (law : FiniteResponses.Direct head tail) : mark table tail env := by
    have yes := directFromSource budget source large left right joint newReading
      (kept _ _ marked) rank rankRoom typedSource sourcePoint row law typed root aliasHead
    obtain ⟨q,degree⟩ := KeyDegree.total head
    have tailWF : WF tail :=
      RankBoolean.formed ((catalog.valid head tail env row).lower degree)
    exact (newReading tail env tailWF typed ((budget.2.2.1 _ _ _ row).2)).mp yes
  rcases catalog.valid head tail env row with instantiation | distribution | own
  · exact direct (.inl instantiation)
  · obtain ⟨j,a,b,headEqual,tailEqual,wa,wb,fresh⟩ := distribution
    subst head tail
    have binders := Patch.sameBinder root aliasHead
    subst j
    exact distributionAtPrefix best built within first keys catalog budget source
      negativeKeep large left right joint atoms oldReading newReading
      (kept _ _ marked) rank rankRoom typedSource sourcePoint
      row wa wb fresh typed root aliasHead
  · exact direct (.inr own)

/-- Recoding the actual table preserves every old bottom query
and produces an actual finite satisfied block of all owned raw rows.
No assertion is made that unowned rows are supplied by this block. -/
theorem encodeOwnedAtPrefix
    (best : Coded.Best h oldP oldS plan top bound z)
    (built : Windows.Plan (Windows.Cover planSeed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (source : Mask h challenge p s)
    (negativeKeep : ∀ c e, mark oldS c e → mark s c e)
    (large : le (prefixWitnessLimit nodes) challenge)
    (left : RankSlice.Slice p top u) (right : RankSlice.Slice s top v)
    (joint : GlobalFiniteTable h u v points table)
    (atoms : Coded.TableAtoms h points table)
    (oldReading : FiniteTableTests.Agrees (Coded.Terminal z) h bottom table)
    (kept : ∀ c e, mark original c e → mark p c e)
    (originalRoom : le original bottom)
    (ranks : ∀ c e, mark original c e →
      ∃ degree, Degree c degree ∧ le degree top) :
    ∃ keyBound code selected,
      lt code (pow (num 2) keyBound) ∧
      (∀ c e, WF c → Assignment.Admissible (names h) e →
        lt (pair c e) bottom →
        (Read (Coded.Terminal code) c e ↔ Read (Coded.Terminal z) c e)) ∧
      Tails (Read (Coded.Terminal code)) h original rows ∧
      lt selected (pow (num 2) rows) ∧ OwnedRows h original rows selected ∧
      FiniteCut.Valid selected ∧ FiniteCut.Satisfied (Coded.Terminal code) selected := by
  have allTails := allAtPrefix best built within first keys catalog budget source
    negativeKeep large left right joint atoms oldReading kept originalRoom ranks
  obtain ⟨keyBound,code,codeSmall,reading⟩ := Coded.encodeTable joint atoms
  have tails : Tails (Read (Coded.Terminal code)) h original rows := by
    intro i body originEnv head tail env key marked formed typedSource
      row typed root aliasHead
    obtain ⟨q,degree⟩ := KeyDegree.total head
    have tailWF : WF tail :=
      RankBoolean.formed ((catalog.valid head tail env row).lower degree)
    exact (reading tail env tailWF typed (budget.tailPoint row)).mpr
      (allTails i body originEnv head tail env key marked formed typedSource
        row typed root aliasHead)
  obtain ⟨selected,selectedSmall,selection,valid,satisfied⟩ :=
    tails.complete catalog.valid
  refine ⟨keyBound,code,selected,codeSmall,?_,tails,
    selectedSmall,selection,valid,satisfied⟩
  intro c e formed typed small
  exact (reading c e formed typed
    (lt_of_lt_of_le small (le_trans budget.1 budget.2.1))).trans
      (oldReading c e formed typed small).symm

#print axioms distributionAtPrefix
#print axioms allAtPrefix
#print axioms encodeOwnedAtPrefix
end LTF.RULES.RankTail.SeedClauses
