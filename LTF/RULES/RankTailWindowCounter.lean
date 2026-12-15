import LTF.RULES.RankTailWindowPatch
import LTF.RULES.RankTailRowRead

/-! Higher instance failures use the actual degree lookup window of
both the source marker and the rule. The later Mask's numeric code
does not occur in the witness or query budget. -/
namespace LTF.RULES.RankTail.WindowPatch
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF Safe Subst)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]

private theorem headPoint {x a d e cut : M}
    (small : lt (pair (KeyTruth.instCode x a d) e) cut) :
    lt (pair (atom 4 x a) e) cut := by
  apply lt_trans _ small
  unfold KeyTruth.instCode pair
  exact mul_lt_mul_of_pos_right
    (pow_lt_pow_two (Choice.leftSmall 3 (atom 4 x a) d)) (zero_lt_succ _)

structure HigherCounter (P : M → Prop)
    (h p plan top r chosen q window bound witnessBound x a aliasEnv y target : M) where
  body : M
  sourceEnv : M
  sourceKey : M
  marked : mark p (atom 4 x body) sourceEnv
  formed : WF body
  admittedSource : Assignment.Admissible (names h) sourceEnv
  degree : Degree (atom 4 x body) q
  higher : lt r q
  belowTop : lt q top
  windowAt : Lookup plan q window
  sourceSmall : lt (pair (atom 4 x body) sourceEnv) window
  headGraph : Key.Graph (num 0) sourceEnv (atom 4 x body) sourceKey
  otherGraph : Key.Graph (num 0) aliasEnv (atom 4 x a) sourceKey
  query : Patch.InstanceCounter (Terminal P h p plan top r chosen)
    h q bound witnessBound x body sourceEnv aliasEnv y target
  trueBefore : Patch.Read P body query.updated

/-- The bound is the plan's already selected lower window. Every
source is obtained at degree q from Windows.Source and therefore
fits Wq independently of the extension Mask's code p. -/
theorem higherAtWindow
    {P : M → Prop} {h p plan top r chosen q window x y a d aliasEnv key : M}
    (seed lower : M)
    (covering : ∀ i a b e f,
      lt (pair (atom 4 i a) e) (S (add seed window)) →
      lt (pair (atom 4 i b) f) (S (add seed window)) →
      ∀ value, Choice.chart Tower.selector i b f value → ∀ left right,
        Next e i value left → Next f i value right →
        lt value (prefixWitnessLimit (S (add seed window))) ∧
        lt (pair a left) lower ∧ lt (pair b right) lower)
    (readWindow : Lookup plan q window)
    (source : Windows.Source h p plan top key)
    (other : Key.Graph (num 0) aliasEnv (atom 4 x a) key)
    (rank : Degree (atom 4 x a) q) (high : lt r q)
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (admitted : Assignment.Admissible (names h) aliasEnv)
    (smallRule : lt (pair (KeyTruth.instCode x a d) aliasEnv) window)
    (oldTarget : Patch.Read P d aliasEnv)
    (newFalse : ¬ Patch.Read (Terminal P h p plan top r chosen) d aliasEnv) :
    Nonempty (HigherCounter P h p plan top r chosen q window lower
      (prefixWitnessLimit (S (add seed window))) x a aliasEnv y d) := by
  obtain ⟨body,sourceEnv,actualWindow,marked,formed,admittedSource,
    degree,below,actualRead,small,graph⟩ := Windows.universalSource source other rank
  have same : actualWindow = window := Diagonal.unique actualRead readWindow
  subst actualWindow
  have room : le window (S (add seed window)) :=
    le_trans (le_add_left seed window) (.inl (lt_succ_self (add seed window)))
  have sourceSmall := lt_of_lt_of_le small room
  have aliasSmall := lt_of_lt_of_le (headPoint smallRule) room
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup aliasEnv y
  have domain : names h value := admitted y value lookup
  obtain ⟨updated,next⟩ := Choice.nextExists sourceEnv x value
  obtain ⟨aliasUpdated,aliasNext⟩ := Choice.nextExists aliasEnv x value
  have selected := Tower.available x a aliasEnv y value lookup
  have limits := covering x body a sourceEnv aliasEnv sourceSmall aliasSmall
    value selected updated aliasUpdated next aliasNext
  obtain ⟨bodyKey,bodyGraph,targetGraph⟩ :=
    Patch.instantiateAlias formed wf graph other safe sub lookup next
  obtain ⟨bodyRank,bodyDegree⟩ := KeyDegree.total body
  obtain ⟨targetRank,targetDegree⟩ := KeyDegree.total d
  exact ⟨{
    body := body
    sourceEnv := sourceEnv
    sourceKey := key
    marked := marked
    formed := formed
    admittedSource := admittedSource
    degree := degree
    higher := high
    belowTop := below
    windowAt := readWindow
    sourceSmall := small
    headGraph := graph
    otherGraph := other
    query := {
      value := value
      updated := updated
      key := bodyKey
      lookup := lookup
      domain := domain
      valueSmall := limits.1
      next := next
      admitted := Assignment.preserves admittedSource domain next.1
      small := limits.2.1
      member := ⟨formed,bodyRank,bodyDegree,KeyDegree.forallBody formed degree bodyDegree⟩
      targetMember := ⟨RawTree.substWF wf sub,targetRank,targetDegree,
        KeyDegree.substitutedBelow wf safe sub rank targetDegree⟩
      bodyGraph := bodyGraph
      targetGraph := targetGraph
      falseBody := fun yes => newFalse
        ((Patch.readAt targetGraph).mpr ((Patch.readAt bodyGraph).mp yes))
      falseTarget := newFalse
    }
    trueBefore := (Patch.readAt bodyGraph).mpr ((Patch.readAt targetGraph).mp oldTarget)
  }⟩

/-- At this exact q-query, lower-q row validity and the actual
strict-slice signs suffice to contradict the higher source marker. -/
theorem HigherCounter.conflict
    {P : M → Prop} {h p negative plan top r chosen q window bound witnessBound
      x a aliasEnv y target challenge u v : M}
    (query : HigherCounter P h p plan top r chosen q window bound witnessBound
      x a aliasEnv y target)
    (predicate : Definable P) (certificate : Mask h challenge p negative)
    (large : le witnessBound challenge)
    (left : RankSlice.Slice p q u) (right : RankSlice.Slice negative q v)
    (atomic : Truncate.AtomicAt
      (Terminal P h p plan top r chosen) query.query.updated)
    (instances : Truncate.LowInstances
      (Terminal P h p plan top r chosen) query.query.updated q (S query.body))
    (distributions : Truncate.LowDistribution
      (Terminal P h p plan top r chosen) query.query.updated q (S query.body))
    (own : Truncate.LowSelf
      (Terminal P h p plan top r chosen) query.query.updated q (S query.body))
    (signs : RowRead.Signs (Terminal P h p plan top r chosen)
      u v query.query.updated (S query.body)) : False := by
  have allowed : lt query.query.value challenge ∨
      Choice.chart Tower.selector x query.body query.sourceEnv query.query.value :=
    .inl (lt_of_lt_of_le query.query.valueSmall large)
  have yes := RowRead.positive certificate query.marked query.degree
    allowed query.query.domain query.query.next left right
    (terminalDefined predicate h p plan top r chosen) atomic
    instances distributions own signs
  exact query.query.falseBody yes

#print axioms higherAtWindow
#print axioms HigherCounter.conflict
end LTF.RULES.RankTail.WindowPatch
