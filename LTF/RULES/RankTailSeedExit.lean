import LTF.RULES.RankTailFiniteTableTests
import LTF.RULES.RankTailSeedDistributions

/-! Canonical distribution goals of an actual fixed positive seed.
The parent universal need not be false. A failed tail supplies its
true fresh guard and false right universal; the finite exit is
started at that child, then fired back to the actual positive parent.
All goals use the same response Mask and the same lower table.
Only the original finite catalogue observations must agree with the
coded reading. Updated body queries use the actual table alone. -/
namespace LTF.RULES.RankTail.FiniteExit
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h seed n start plan top bottom rows nodes points challenge p s
  ceiling u v table i body originEnv degree base : M}

/-- A single larger slice table consumes every actual parent whose
degree is at most its ceiling. The parent force itself still uses
its own strict degree slice. -/
theorem excludeOnHigher
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (source : Mask h challenge p s)
    (marked : mark p (atom 4 i body) originEnv)
    (rank : Degree (atom 4 i body) degree) (rankRoom : le degree ceiling)
    (typed : Assignment.Admissible (names h) originEnv)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (large : le (prefixWitnessLimit nodes) challenge)
    (left : RankSlice.Slice p ceiling u) (right : RankSlice.Slice s ceiling v)
    (joint : GlobalFiniteTable h u v points table)
    (matching : FiniteTableTests.Agrees P h nodes table)
    (records : ∀ a, lt a (S body) → bit base a →
      Endpoint P h s plan top rows ceiling bottom i originEnv a)
    (tested : InternalHorn.Derived
      (FiniteTests.Rule P h rows i originEnv) base (S body) body) : False := by
  have heads : ∀ a, lt a (S body) →
      lt (pair (atom 4 i a) originEnv) nodes := by
    intro a small
    rcases lt_succ.mp small with less | equal
    · exact MultiArchiveMax.pointSmall
        (le_of_lt (Conditional.headSmall i less)) (budget.sourcePoint point)
    · subst a
      exact budget.sourcePoint point
  obtain ⟨value,updated,below,domain,next,no⟩ :=
    FiniteTableTests.counter built within first budget source left right joint
      matching typed heads records tested
  have query := budget.allUpdates i body originEnv value updated
    (budget.sourcePoint point) below next
  obtain ⟨actual,actualNext,forced⟩ :=
    ((source (atom 4 i body) originEnv (.inl marked)).2.2.2
      i body degree rfl rank).1 marked value
        (.inl (lt_of_lt_of_le below large)) domain
  have same : actual = updated := Choice.nextUnique actualNext next
  subst actual
  have atUpdate := Assignment.preserves typed domain next.1
  have yes : mark table body updated :=
    (joint.forces atUpdate query
      (FiniteMarked.TailForces.onHigher forced rankRoom left right)).mpr trivial
  exact no yes

end LTF.RULES.RankTail.FiniteExit

namespace LTF.RULES.RankTail.SeedDistributions
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound z planSeed n start bottom rows nodes points
  challenge u v table original goals : M}

/-- An actual fresh distribution row for an actual positive parent
is satisfied. The finite descent starts at the false right child,
not at the parent head, whose value may already be true in Best. -/
theorem distributionFromBest {i body originEnv a b env key degree : M}
    (best : Coded.Best h p s plan top bound z)
    (built : Windows.Plan (Windows.Cover planSeed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (source : Mask h challenge p s)
    (large : le (prefixWitnessLimit nodes) challenge)
    (left : RankSlice.Slice p top u) (right : RankSlice.Slice s top v)
    (joint : GlobalFiniteTable h u v points table)
    (matching : FiniteTableTests.Agrees (Coded.Terminal z) h nodes table)
    (marked : mark p (atom 4 i body) originEnv)
    (rank : Degree (atom 4 i body) degree) (rankRoom : le degree top)
    (typedSource : Assignment.Admissible (names h) originEnv)
    (sourcePoint : lt (pair (atom 4 i body) originEnv) bottom)
    (row : FiniteCut.At rows (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env)
    (wa : WF a) (wb : WF b) (fresh : Absent i a)
    (typed : Assignment.Admissible (names h) env)
    (root : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (aliasHead : Key.Graph (num 0) env (atom 4 i (atom 3 a b)) key) :
    Read (Coded.Terminal z) (atom 3 a (atom 4 i b)) env := by
  apply Classical.byContradiction
  intro failed
  have predicate := Coded.terminalDefined z
  have noArrow : ¬ (Read (Coded.Terminal z) a env →
      Read (Coded.Terminal z) (atom 4 i b) env) :=
    fun yes => failed ((Patch.implication predicate a (atom 4 i b) env).mpr yes)
  have condition : Read (Coded.Terminal z) a env := by
    apply Classical.byContradiction
    exact fun no => noArrow (fun yes => (no yes).elim)
  have denied : ¬ Read (Coded.Terminal z) (atom 4 i b) env :=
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
  have noKey : ¬ Coded.Terminal z targetKey :=
    fun yes => denied ((Coded.readLeaf
      (z := z) ⟨i,b,.inr (.inr rfl)⟩ aliasTarget).mpr yes)
  obtain ⟨base,tests,records,derived,closed⟩ :=
    FiniteExit.compile predicate h s plan top rows top bottom i originEnv (S body)
  have childTest :=
    FiniteExit.tested best built within first keys catalog records
      children.2 targetRank belowTop (le_of_lt belowTop) rootTarget childPoint
      (keys _ _ _ childPoint rootTarget) noKey
      (lt_trans shorter (lt_succ_self body))
  have edge : FiniteTests.Step
      (Coded.Terminal z) h rows i originEnv body child :=
    ⟨leftBody,a,b,env,key,shape,children.1,children.2,row,
      wa,wb,fresh,typed,root,aliasHead,condition⟩
  have parentTest : InternalHorn.Derived
      (FiniteTests.Rule (Coded.Terminal z) h rows i originEnv) base (S body) body :=
    InternalHorn.fire (lt_succ_self body) ⟨child,rfl,edge⟩ childTest childTest
  exact FiniteExit.excludeOnHigher built within first budget source marked
    rank rankRoom typedSource sourcePoint large left right joint matching
    (fun c _ present => ((records c).mp present).2) parentTest

/-- All original source points are bounded directly by their fixed
support code. The same Mask, slices, table and matching are used for
the entire family, including parents of different degrees. -/
theorem allRowsFromBest
    (best : Coded.Best h p s plan top bound z)
    (built : Windows.Plan (Windows.Cover planSeed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (source : Mask h challenge p s)
    (large : le (prefixWitnessLimit nodes) challenge)
    (left : RankSlice.Slice p top u) (right : RankSlice.Slice s top v)
    (joint : GlobalFiniteTable h u v points table)
    (matching : FiniteTableTests.Agrees (Coded.Terminal z) h nodes table)
    (kept : ∀ c e, mark original c e → mark p c e)
    (originalRoom : le original bottom)
    (ranks : ∀ c e, mark original c e →
      ∃ degree, Degree c degree ∧ le degree top) :
    AllRows (Coded.Terminal z) h original rows := by
  intro i body sourceEnv a b env key marked formed sourceTyped
    row wa wb fresh typed root aliasHead
  obtain ⟨degree,rank,rankRoom⟩ := ranks _ _ marked
  exact distributionFromBest best built within first keys catalog budget source
    large left right joint matching (kept _ _ marked) rank rankRoom sourceTyped
    (lt_of_lt_of_le (Names.bit_lt marked) originalRoom)
    row wa wb fresh typed root aliasHead

/-- Every actual canonical goal is true. The finite goal set was
encoded from the original support and catalogue before Best or the
response Mask; no goal is promoted to a source marker. -/
theorem Goals.fromBest (records : Goals h original rows goals)
    (best : Coded.Best h p s plan top bound z)
    (built : Windows.Plan (Windows.Cover planSeed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (source : Mask h challenge p s)
    (large : le (prefixWitnessLimit nodes) challenge)
    (left : RankSlice.Slice p top u) (right : RankSlice.Slice s top v)
    (joint : GlobalFiniteTable h u v points table)
    (matching : FiniteTableTests.Agrees (Coded.Terminal z) h nodes table)
    (kept : ∀ c e, mark original c e → mark p c e)
    (originalRoom : le original bottom)
    (ranks : ∀ c e, mark original c e →
      ∃ degree, Degree c degree ∧ le degree top) :
    FiniteCut.Demands (Coded.Terminal z) goals :=
  records.readingIff.mpr
    (allRowsFromBest best built within first keys catalog budget source
      large left right joint matching kept originalRoom ranks)

/-- Every alias tail is read in that same actual table. Its point
bound comes from the preselected catalogue budget, independently of
the size of the canonical source spelling. -/
theorem AllRows.inTable {P : M → Prop}
    (all : AllRows P h original rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (matching : FiniteTableTests.Agrees P h nodes table)
    {i body sourceEnv a b env key : M}
    (marked : mark original (atom 4 i body) sourceEnv)
    (formed : WF body) (sourceTyped : Assignment.Admissible (names h) sourceEnv)
    (row : FiniteCut.At rows (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env)
    (wa : WF a) (wb : WF b) (fresh : Absent i a)
    (typed : Assignment.Admissible (names h) env)
    (root : Key.Graph (num 0) sourceEnv (atom 4 i body) key)
    (aliasHead : Key.Graph (num 0) env (atom 4 i (atom 3 a b)) key) :
    mark table (atom 3 a (atom 4 i b)) env :=
  (matching _ _ (RawTree.wfImpIntro wa (RawTree.wfAllIntro i wb))
    typed ((budget.2.2.1 _ _ _ row).2)).mp
      (all i body sourceEnv a b env key marked formed sourceTyped
        row wa wb fresh typed root aliasHead)

/-- The output bound of collect is fixed solely by the original
support. Whenever the actual table covers it, the complete canonical
goal code itself is simultaneously true in that table. -/
theorem Goals.inTable {P : M → Prop} {goalBound : M}
    (records : Goals h original rows goals)
    (demands : FiniteCut.Demands P goals)
    (bounded : ∀ c e, mark goals c e → lt (pair c e) goalBound)
    (room : le goalBound nodes)
    (matching : FiniteTableTests.Agrees P h nodes table) :
    ∀ c e, mark goals c e → mark table c e := by
  intro c e hit
  obtain ⟨i,a,b,f,key,row,wa,wb,fresh,typed,otherTyped,formed,root,other⟩ :=
    records.realize hit
  exact (matching c e formed typed
    (lt_of_lt_of_le (bounded c e hit) room)).mp (demands c e hit)

#print axioms distributionFromBest
#print axioms allRowsFromBest
#print axioms Goals.fromBest
#print axioms AllRows.inTable
#print axioms Goals.inTable
end LTF.RULES.RankTail.SeedDistributions
