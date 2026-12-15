import LTF.RULES.RankTailConditionalFinite
import LTF.RULES.RankTailRowRead

/-! The chosen-key instance counter is bounded using the original
source point and the offending raw-instance point. Its false query
returns to the original source body. The degree recorded below is
the original parent degree, not the smaller chosen degree. -/
namespace LTF.RULES.RankTail.Conditional
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF Safe Subst)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]

private theorem instanceHeadPoint {x a d e cut : M}
    (small : lt (pair (KeyTruth.instCode x a d) e) cut) :
    lt (pair (atom 4 x a) e) cut := by
  apply lt_trans _ small
  unfold KeyTruth.instCode pair
  exact mul_lt_mul_of_pos_right
    (pow_lt_pow_two (Choice.leftSmall 3 (atom 4 x a) d)) (zero_lt_succ _)

structure SourceCounter (P : M → Prop)
    (h seed sourceRank i sourceBody sourceEnv selectedBody
      bound witnessBound aliasEnv y : M) where
  value : M
  updated : M
  marked : mark seed (atom 4 i sourceBody) sourceEnv
  degree : Degree (atom 4 i sourceBody) sourceRank
  lookup : Lookup aliasEnv y value
  domain : names h value
  valueSmall : lt value witnessBound
  next : Next sourceEnv i value updated
  admitted : Assignment.Admissible (names h) updated
  small : lt (pair sourceBody updated) bound
  member : RankSlice.Family sourceRank sourceBody
  falseSource : ¬ Patch.Read P sourceBody updated
  falseSelected : ¬ Patch.Read P selectedBody updated

theorem BoundedMinimal.ownAtBox
    {P Q : M → Prop} {h i sourceBody sourceEnv sourceRank : M}
    (selected : BoundedMinimal P h i sourceBody sourceEnv)
    (seed upper lower : M)
    (covering : ∀ i a b e f,
      lt (pair (atom 4 i a) e) (S (add seed upper)) →
      lt (pair (atom 4 i b) f) (S (add seed upper)) →
      ∀ value, Choice.chart Tower.selector i b f value → ∀ left right,
        Next e i value left → Next f i value right →
        lt value (prefixWitnessLimit (S (add seed upper))) ∧
        lt (pair a left) lower ∧ lt (pair b right) lower)
    (marked : mark seed (atom 4 i sourceBody) sourceEnv)
    (formed : WF sourceBody) (rank : Degree (atom 4 i sourceBody) sourceRank)
    (predicate : Definable P) (newPredicate : Definable Q)
    (agreement : ∀ c f, RankBoolean.Hull selected.degree c →
      (Patch.Read Q c f ↔ Patch.Read P c f))
    {j y a d aliasEnv : M}
    (wf : WF a) (safe : Safe j y a) (sub : Subst j y a d)
    (admitted : Assignment.Admissible (names h) aliasEnv)
    (graph : Key.Graph (num 0) aliasEnv (atom 4 j a) selected.key)
    (smallRule : lt (pair (KeyTruth.instCode j a d) aliasEnv) upper)
    (failed : ¬ Patch.Read Q (KeyTruth.instCode j a d) aliasEnv) :
    Nonempty (SourceCounter P h seed sourceRank i sourceBody sourceEnv selected.body
      lower (prefixWitnessLimit (S (add seed upper))) aliasEnv y) := by
  have binders := Patch.sameBinder selected.graph graph
  subst j
  obtain ⟨value,updated,lookup,domain,next,falseSource,falseSelected⟩ :=
    selected.ownInstanceCounterOfAgreement predicate newPredicate agreement
      wf safe sub admitted graph failed
  obtain ⟨aliasUpdated,aliasNext⟩ := Choice.nextExists aliasEnv i value
  have rootSmall : lt (pair (atom 4 i sourceBody) sourceEnv) (S (add seed upper)) :=
    lt_of_lt_of_le (Names.bit_lt marked)
      (le_trans (le_add_right seed upper) (.inl (lt_succ_self (add seed upper))))
  have aliasSmall : lt (pair (atom 4 i a) aliasEnv) (S (add seed upper)) :=
    lt_of_lt_of_le (instanceHeadPoint smallRule)
      (le_trans (le_add_left seed upper) (.inl (lt_succ_self (add seed upper))))
  have selectedValue := Tower.available i a aliasEnv y value lookup
  have limits := covering i sourceBody a sourceEnv aliasEnv
    rootSmall aliasSmall value selectedValue updated aliasUpdated next aliasNext
  obtain ⟨bodyRank,bodyDegree⟩ := KeyDegree.total sourceBody
  exact ⟨{
    value := value
    updated := updated
    marked := marked
    degree := rank
    lookup := lookup
    domain := domain
    valueSmall := limits.1
    next := next
    admitted := Assignment.preserves selected.descendant.2.1 domain next.1
    small := limits.2.1
    member := ⟨formed,bodyRank,bodyDegree,KeyDegree.forallBody formed rank bodyDegree⟩
    falseSource := falseSource
    falseSelected := falseSelected
  }⟩

/-- This consumes the original source row. Its remaining low-major
premises are bounded by sourceRank; they are not inferred from
minimality at the chosen, possibly smaller, degree. -/
theorem SourceCounter.conflict
    {P : M → Prop} {h seed seedNo sourceRank i sourceBody sourceEnv
      selectedBody bound witnessBound aliasEnv y challenge actualP actualS u v : M}
    (query : SourceCounter P h seed sourceRank i sourceBody sourceEnv
      selectedBody bound witnessBound aliasEnv y)
    (predicate : Definable P)
    (source : Mask h challenge actualP actualS)
    (keep : Free.Includes seed seedNo actualP actualS)
    (large : le witnessBound challenge)
    (left : RankSlice.Slice actualP sourceRank u)
    (right : RankSlice.Slice actualS sourceRank v)
    (atomic : Truncate.AtomicAt P query.updated)
    (instances : Truncate.LowInstances P query.updated sourceRank (S sourceBody))
    (distributions : Truncate.LowDistribution P query.updated sourceRank (S sourceBody))
    (own : Truncate.LowSelf P query.updated sourceRank (S sourceBody))
    (signs : RowRead.Signs P u v query.updated (S sourceBody)) : False := by
  have allowed : lt query.value challenge ∨
      Choice.chart Tower.selector i sourceBody sourceEnv query.value :=
    .inl (lt_of_lt_of_le query.valueSmall large)
  have yes := RowRead.positive source (keep.1 _ _ query.marked) query.degree
    allowed query.domain query.next left right predicate atomic
    instances distributions own signs
  exact query.falseSource yes

#print axioms BoundedMinimal.ownAtBox
#print axioms SourceCounter.conflict
end LTF.RULES.RankTail.Conditional
