import LTF.RULES.RankTailResponseTruth
import LTF.RULES.RankTailConditionalFinite

/-! Least false descendants with responses stable under actual prefix
continuation. Leastness is internal and the source spelling interval
and assignment are fixed. The result concerns the old finite prefix;
it does not assert that changing a bit preserves extendibility. -/
namespace LTF.RULES.RankTail.ResponseChoice
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
open ResponsePrefixes (Family Responds)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k t i limit env body degree : M}

def Descendant (h r seedP seedS k t i limit env body degree : M) :=
  lt body limit ∧ WF body ∧ Degree (atom 4 i body) degree ∧
    ¬ mark t (atom 4 i body) env ∧ Responds h r seedP seedS k t i body env

def Possible (h r seedP seedS k t i limit env degree : M) :=
  ∃ body, Descendant h r seedP seedS k t i limit env body degree

theorem possibleDefined (h r seedP seedS k t i limit env : M) :
    Definable (Possible h r seedP seedS k t i limit env) := by
  unfold Definable Possible Descendant atom
  repeat' first
    | apply app₂ (ResponsePrefixes.respondsDefined h r seedP seedS k t i)
    | apply app₁ NormImages.wfDefined
    | apply app₂ KeyDegree.defined
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_ex

structure Minimal (h r seedP seedS k t i limit env : M) where
  body : M
  degree : M
  key : M
  below : lt body limit
  formed : WF body
  rank : Degree (atom 4 i body) degree
  falseHead : ¬ mark t (atom 4 i body) env
  responds : Responds h r seedP seedS k t i body env
  graph : Key.Graph (num 0) env (atom 4 i body) key
  least : ∀ c q, Descendant h r seedP seedS k t i limit env c q → ¬ lt q degree

theorem choose (candidate : Descendant h r seedP seedS k t i limit env body degree) :
    Nonempty (Minimal h r seedP seedS k t i limit env) := by
  obtain ⟨q,⟨c,small,wf,rank,no,response⟩,least⟩ :=
    Names.least (possibleDefined h r seedP seedS k t i limit env) degree ⟨body,candidate⟩
  obtain ⟨key,graph⟩ := Key.total env (atom 4 i c) (num 0)
  exact ⟨{
    body := c
    degree := q
    key := key
    below := small
    formed := wf
    rank := rank
    falseHead := no
    responds := response
    graph := graph
    least := fun c q source lower => least q lower ⟨c,source⟩
  }⟩

theorem Minimal.degreeLe (selected : Minimal h r seedP seedS k t i limit env)
    (candidate : Descendant h r seedP seedS k t i limit env body degree) :
    le selected.degree degree :=
  le_of_not_lt (selected.least body degree candidate)

theorem Minimal.pointSmall (selected : Minimal h r seedP seedS k t i limit env)
    (rootSmall : lt (pair (atom 4 i limit) env) k) :
    lt (pair (atom 4 i selected.body) env) k :=
  MultiArchiveMax.pointSmall (.inl (Conditional.headSmall i selected.below)) rootSmall

/-- The actual positive parent supplies the entire response property.
Only the displayed antecedent bit is taken from the finite prefix. -/
theorem fromDistribution
    {sourceBody sourceEnv parentKey a b : M}
    (marked : mark seedP (atom 4 i sourceBody) sourceEnv)
    (rank : Degree (atom 4 i sourceBody) r)
    (sourceWF : WF sourceBody)
    (sourceTyped : Assignment.Admissible (names h) sourceEnv)
    (sourceGraph : Key.Graph (num 0) sourceEnv (atom 4 i sourceBody) parentKey)
    (wa : WF a) (wb : WF b) (absent : Absent i a)
    (typed : Assignment.Admissible (names h) env)
    (majorGraph : Key.Graph (num 0) env (atom 4 i (atom 3 a b)) parentKey)
    (small : lt (pair a env) k) (condition : mark t a env)
    (denied : ¬ mark t (atom 4 i b) env) :
    Nonempty (Minimal h r seedP seedS k t i (atom 3 a b) env) := by
  have original : Responds h r seedP seedS k t i sourceBody sourceEnv :=
    ResponsePrefixes.parentResponds marked rank sourceTyped
  have displayed := ResponsePrefixes.Responds.alias original
    sourceWF (RawTree.wfImpIntro wa wb) sourceTyped typed sourceGraph majorGraph
  have response := ResponsePrefixes.Responds.drop displayed wa absent typed small condition
  obtain ⟨q,degree⟩ := KeyDegree.total (atom 4 i b)
  exact choose ⟨Choice.rightSmall 3 a b,wb,degree,denied,response⟩

/-- Every direct instantiation or WF-self target of the chosen head
which is queried in this prefix is already true in that same prefix. -/
theorem Minimal.direct
    (selected : Minimal h r seedP seedS k t i limit env)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (typed : Assignment.Admissible (names h) env)
    {head tail otherEnv : M}
    (law : FiniteResponses.Direct head tail)
    (admitted : Assignment.Admissible (names h) otherEnv)
    (graph : Key.Graph (num 0) otherEnv head selected.key)
    (small : lt (pair tail otherEnv) k) : mark t tail otherEnv := by
  rcases law with ⟨j,y,a,rfl,wf,safe,sub⟩ | ⟨j,a,rfl,rfl,wf⟩
  · exact ResponsePrefixes.Responds.instanceAt selected.responds stable
      selected.formed typed selected.graph wf safe sub admitted graph small
  · exact ResponsePrefixes.Responds.selfAt selected.responds stable
      selected.formed typed selected.graph wf admitted graph small

/-- A further conditional distribution failure returns a proper right
child to the same spelling and assignment. Its eventual response is
proved for all actual continuations, so leastness remains applicable
after any later query enlargement. -/
theorem Minimal.distribution
    (selected : Minimal h r seedP seedS k t i limit env)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (typed : Assignment.Admissible (names h) env)
    (rootSmall : lt (pair (atom 4 i limit) env) k)
    {j a b otherEnv : M}
    (wa : WF a) (wb : WF b) (absent : Absent j a)
    (admitted : Assignment.Admissible (names h) otherEnv)
    (graph : Key.Graph (num 0) otherEnv (atom 4 j (atom 3 a b)) selected.key)
    (small : lt (pair (atom 3 a (atom 4 j b)) otherEnv) k) :
    mark t (atom 3 a (atom 4 j b)) otherEnv := by
  have binders := Patch.sameBinder selected.graph graph
  subst j
  apply (ResponsePrefixes.prefixImplication stable admitted small).mpr
  intro condition
  apply Classical.byContradiction
  intro denied
  have conditionSmall : lt (pair a otherEnv) k :=
    MultiArchiveMax.pointSmall (.inl (Choice.leftSmall 3 a (atom 4 i b))) small
  have targetSmall : lt (pair (atom 4 i b) otherEnv) k :=
    MultiArchiveMax.pointSmall (.inl (Choice.rightSmall 3 a (atom 4 i b))) small
  obtain ⟨left,right,targetKey,shape,rootTarget,aliasTarget⟩ :=
    Conditional.rightHead selected.graph graph
  have children : WF left ∧ WF right :=
    DistFresh.wfImpChildren (shape ▸ selected.formed)
  have rightBelow : lt right selected.body := by
    rw [shape]
    exact Choice.rightSmall 3 left right
  have below : lt right limit := lt_trans rightBelow selected.below
  have rightSmall : lt (pair (atom 4 i right) env) k :=
    MultiArchiveMax.pointSmall (.inl (Conditional.headSmall i rightBelow))
      (selected.pointSmall rootSmall)
  have noRoot : ¬ mark t (atom 4 i right) env := by
    intro yes
    exact denied ((ResponsePrefixes.prefixCoherent stable
      (RawTree.wfAllIntro i children.2) (RawTree.wfAllIntro i wb)
      typed admitted rightSmall targetSmall rootTarget aliasTarget).mp yes)
  have displayed := ResponsePrefixes.Responds.alias selected.responds
    selected.formed (RawTree.wfImpIntro wa wb) typed admitted selected.graph graph
  have dropped := ResponsePrefixes.Responds.drop displayed wa absent admitted
    conditionSmall condition
  have response := ResponsePrefixes.Responds.alias dropped wb children.2
    admitted typed aliasTarget rootTarget
  obtain ⟨q,degree⟩ := KeyDegree.total (atom 4 i right)
  have parentRank : Degree (atom 4 i (atom 3 left right)) selected.degree :=
    shape ▸ selected.rank
  exact selected.least right q ⟨below,children.2,degree,noRoot,response⟩
    (DistRank.targetBelow parentRank degree)

theorem Minimal.belowSource
    {sourceBody sourceEnv parentKey a b : M}
    (selected : Minimal h r seedP seedS k t i (atom 3 a b) env)
    (marked : mark seedP (atom 4 i sourceBody) sourceEnv)
    (rank : Degree (atom 4 i sourceBody) r)
    (sourceWF : WF sourceBody)
    (sourceTyped : Assignment.Admissible (names h) sourceEnv)
    (sourceGraph : Key.Graph (num 0) sourceEnv (atom 4 i sourceBody) parentKey)
    (wa : WF a) (wb : WF b) (absent : Absent i a)
    (typed : Assignment.Admissible (names h) env)
    (majorGraph : Key.Graph (num 0) env (atom 4 i (atom 3 a b)) parentKey)
    (small : lt (pair a env) k) (condition : mark t a env)
    (denied : ¬ mark t (atom 4 i b) env) :
    lt selected.degree r := by
  have original : Responds h r seedP seedS k t i sourceBody sourceEnv :=
    ResponsePrefixes.parentResponds marked rank sourceTyped
  have displayed := ResponsePrefixes.Responds.alias original
    sourceWF (RawTree.wfImpIntro wa wb) sourceTyped typed sourceGraph majorGraph
  have response := ResponsePrefixes.Responds.drop displayed wa absent typed small condition
  obtain ⟨targetDegree,targetRank⟩ := KeyDegree.total (atom 4 i b)
  obtain ⟨majorDegree,majorRank⟩ := KeyDegree.total (atom 4 i (atom 3 a b))
  have ranks := Key.measureCoincide (RawTree.wfAllIntro i sourceWF)
    sourceGraph majorGraph rank majorRank
  have chosenBound := selected.degreeLe
    ⟨Choice.rightSmall 3 a b,wb,targetRank,denied,response⟩
  have targetBound := DistRank.targetBelow majorRank targetRank
  rw [← ranks] at targetBound
  exact lt_of_le_of_lt chosenBound targetBound

#print axioms possibleDefined
#print axioms choose
#print axioms fromDistribution
#print axioms Minimal.direct
#print axioms Minimal.distribution
#print axioms Minimal.belowSource
end LTF.RULES.RankTail.ResponseChoice
