import LTF.RULES.RankTailMarkedDist
import LTF.RULES.RankTailNegativeSource
import LTF.RULES.RankTailObservationFresh

/-! Persistent conditional refutation for actual same-key source
spellings on both sides of distribution. The displayed fresh guard
is connected to the actual source's canonical left child by key
release, without assuming syntactic freshness of that child. The
support stays strictly below the positive parent's degree. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r i a b c sourceBody sourceEnv displayEnv negativeEnv : M}
variable {p s u v majorKey targetKey : M}

/-- The existing genuine two-body support is retained. The extra
fields attach its canonical guard to the original displayed guard. -/
structure AliasedMarkedDistribution
    (h r i sourceBody sourceEnv a displayEnv c negativeEnv : M) where
  left : M
  right : M
  body : sourceBody = atom 3 left right
  core : MarkedDistribution h r i left right c sourceEnv negativeEnv
  displayedWF : WF a
  displayedAdmitted : Assignment.Admissible (names h) displayEnv
  displayedGraph : Key.Graph (num 0) displayEnv a core.conditionKey
  displayedSmall : lt (pair a displayEnv) core.bound

theorem AliasedMarkedDistribution.excludes
    (query : AliasedMarkedDistribution
      h r i sourceBody sourceEnv a displayEnv c negativeEnv) {table : M}
    (actual : GlobalFiniteTable h query.core.positive query.core.negative
      query.core.bound table) : ¬ mark table a displayEnv := by
  intro yes
  exact query.core.excludes actual
    ((actual.2 a displayEnv query.left sourceEnv query.core.conditionKey
      query.displayedSmall query.core.rootSmall
      query.displayedWF query.core.antecedentWF
      query.displayedAdmitted query.core.rootAdmitted
      query.displayedGraph query.core.rootGraph).mp yes)

private theorem sixBound (a b c d e f : M) :
    ∃ bound, lt a bound ∧ lt b bound ∧ lt c bound ∧
      lt d bound ∧ lt e bound ∧ lt f bound := by
  let left := pair a b
  let middle := pair c d
  let right := pair e f
  let rest := pair middle right
  let whole := pair left rest
  have leftSmall : lt left whole := fst_lt_pair left rest
  have restSmall : lt rest whole := snd_lt_pair left rest
  have middleSmall : lt middle whole :=
    lt_trans (fst_lt_pair middle right) restSmall
  have rightSmall : lt right whole :=
    lt_trans (snd_lt_pair middle right) restSmall
  exact ⟨whole,lt_trans (fst_lt_pair a b) leftSmall,
    lt_trans (snd_lt_pair a b) leftSmall,
    lt_trans (fst_lt_pair c d) middleSmall,
    lt_trans (snd_lt_pair c d) middleSmall,
    lt_trans (fst_lt_pair e f) rightSmall,
    lt_trans (snd_lt_pair e f) rightSmall⟩

/-- The canonical guard is invariant at this actual binder update,
because it is the same value key as the displayed fresh guard.
This does not assume Raw.Absent for the canonical spelling. -/
private theorem changedLeft
    {left right updated value key : M}
    (formed : WF (atom 3 left right)) (wa : WF a) (fresh : Absent i a)
    (origin : Key.Graph (num 0) sourceEnv (atom 4 i (atom 3 left right)) key)
    (aliasGraph : Key.Graph (num 0) displayEnv (atom 4 i (atom 3 a b)) key)
    (next : Next sourceEnv i value updated) :
    ∃ conditionKey, Key.Graph (num 0) sourceEnv left conditionKey ∧
      Key.Graph (num 0) updated left conditionKey ∧
      Key.Graph (num 0) displayEnv a conditionKey := by
  obtain ⟨l,d,keyBefore,shape,beforeWF,before,displayBefore⟩ :=
    Conditional.leftFresh formed wa fresh origin aliasGraph
  have parts := pair_inj (pair_inj shape).2
  have leftEqual : left = l := parts.1
  subst l
  obtain ⟨headKey,afterHead⟩ :=
    Key.total updated (atom 4 i (atom 3 left right)) (num 0)
  have unchanged := Key.absentChange (RawTree.wfAllIntro i formed)
    (RawTree.absentAllBound i (atom 3 left right)) next.1 origin afterHead
  have headAfter : Key.Graph (num 0) updated
      (atom 4 i (atom 3 left right)) key := unchanged.symm ▸ afterHead
  obtain ⟨l,d,keyAfter,shape,_,after,displayAfter⟩ :=
    Conditional.leftFresh formed wa fresh headAfter aliasGraph
  have leftEqual : left = l := (pair_inj (pair_inj shape).2).1
  subst l
  have keys : keyBefore = keyAfter := Key.unique displayBefore displayAfter
  exact ⟨keyBefore,before,keys.symm ▸ after,displayBefore⟩

/-- Neither source is replaced by a merely true/false valuation bit.
The negative source supplies a fixed permitted witness; both actual
body supports are merged strictly below the positive parent degree. -/
theorem aliasedMarkedDistribution
    {j k : M}
    (positiveLive : Live h p s) (negativeLive : Live h u v)
    (positive : mark p (atom 4 i sourceBody) sourceEnv)
    (negative : mark v (atom 4 j c) negativeEnv)
    (wa : WF a) (wb : WF b) (fresh : Absent k a)
    (rank : Degree (atom 4 i sourceBody) r)
    (typedSource : Assignment.Admissible (names h) sourceEnv)
    (typedDisplay : Assignment.Admissible (names h) displayEnv)
    (typedNegative : Assignment.Admissible (names h) negativeEnv)
    (sourceGraph : Key.Graph (num 0) sourceEnv (atom 4 i sourceBody) majorKey)
    (displayGraph : Key.Graph (num 0) displayEnv (atom 4 k (atom 3 a b)) majorKey)
    (targetGraph : Key.Graph (num 0) displayEnv (atom 4 k b) targetKey)
    (negativeGraph : Key.Graph (num 0) negativeEnv (atom 4 j c) targetKey) :
    Nonempty (AliasedMarkedDistribution
      h r i sourceBody sourceEnv a displayEnv c negativeEnv) := by
  have sameMajor := Patch.sameBinder sourceGraph displayGraph
  subst k
  have sameMinor := Patch.sameBinder targetGraph negativeGraph
  subst j
  have sourceWF : WF sourceBody :=
    NormImages.wfAll (positiveLive.formed (.inl positive))
  have negativeWF : WF c :=
    NormImages.wfAll (negativeLive.formed (.inr negative))
  obtain ⟨left,right,rightKey,shape,sourceRight,displayRight⟩ :=
    Conditional.rightHead sourceGraph displayGraph
  have canonicalKey : rightKey = targetKey := Key.unique displayRight targetGraph
  have actualRight : Key.Graph (num 0) sourceEnv (atom 4 i right) targetKey :=
    canonicalKey ▸ sourceRight
  subst sourceBody
  have children : WF left ∧ WF right := DistFresh.wfImpChildren sourceWF
  obtain ⟨rightDegree,rightRank⟩ := KeyDegree.total (atom 4 i right)
  obtain ⟨negativeDegree,negativeRank⟩ := KeyDegree.total (atom 4 i c)
  have equalRanks := Key.measureCoincide (RawTree.wfAllIntro i children.2)
    actualRight negativeGraph rightRank negativeRank
  have rightLower := DistRank.targetBelow rank rightRank
  have negativeLower : lt negativeDegree r := equalRanks ▸ rightLower
  obtain ⟨value,negativeUpdate,negativeP,negativeS,domain,allowed,
      negativeNext,lowNegative,negativeForce⟩ :=
    NegativeSource.body negativeLive negative negativeRank
  obtain ⟨sourceUpdate,sourceNext⟩ := Choice.nextExists sourceEnv i value
  obtain ⟨positiveP,positiveS,lowPositive,positiveForce⟩ :=
    positiveBody positiveLive positive rank domain sourceNext
  obtain ⟨yes,no,live,keepPositive,keepNegative⟩ :=
    lowPositive.merge (lowNegative.raise (.inl negativeLower))
  obtain ⟨bodyKey,bodyGraph,aliasGraph⟩ :=
    releaseHeads children.2 actualRight negativeGraph sourceNext negativeNext
  obtain ⟨conditionKey,rootGuard,changedGuard,displayGuard⟩ :=
    changedLeft sourceWF wa fresh sourceGraph displayGraph sourceNext
  obtain ⟨bound,majorSmall,targetSmall,aliasSmall,rootSmall,changedSmall,displaySmall⟩ :=
    sixBound (pair (atom 3 left right) sourceUpdate) (pair right sourceUpdate)
      (pair c negativeUpdate) (pair left sourceEnv) (pair left sourceUpdate)
      (pair a displayEnv)
  let core : MarkedDistribution h r i left right c sourceEnv negativeEnv := {
    witness := value
    leftEnv := sourceUpdate
    rightEnv := negativeUpdate
    positive := yes
    negative := no
    bound := bound
    bodyKey := bodyKey
    conditionKey := conditionKey
    domain := domain
    selected := allowed
    leftNext := sourceNext
    rightNext := negativeNext
    rootAdmitted := typedSource
    leftAdmitted := Assignment.preserves typedSource domain sourceNext.1
    rightAdmitted := Assignment.preserves typedNegative domain negativeNext.1
    antecedentWF := children.1
    targetWF := children.2
    aliasWF := negativeWF
    live := live
    majorForce := positiveForce.mono keepPositive
    counterForce := negativeForce.mono keepNegative
    targetGraph := bodyGraph
    aliasGraph := aliasGraph
    rootGraph := rootGuard
    changedGraph := changedGuard
    majorSmall := majorSmall
    targetSmall := targetSmall
    aliasSmall := aliasSmall
    rootSmall := rootSmall
    changedSmall := changedSmall
  }
  exact ⟨{
    left := left
    right := right
    body := rfl
    core := core
    displayedWF := wa
    displayedAdmitted := typedDisplay
    displayedGraph := displayGuard
    displayedSmall := displaySmall
  }⟩

/-- Original persistent lower support is retained literally; no
unproved preservation of a chosen Boolean history is inserted. -/
theorem AliasedMarkedDistribution.withSupport
    (query : AliasedMarkedDistribution
      h r i sourceBody sourceEnv a displayEnv c negativeEnv)
    (base : RankedLive h r p s) :
    ∃ yes no, RankedLive h r yes no ∧ Free.Includes p s yes no ∧
      ∀ table, GlobalFiniteTable h yes no query.core.bound table →
        ¬ mark table a displayEnv := by
  obtain ⟨yes,no,live,keepQuery,keepBase⟩ := query.core.live.merge base
  exact ⟨yes,no,live,keepBase,fun table actual =>
    query.excludes (actual.pull keepQuery)⟩

theorem AliasedMarkedDistribution.realize
    (query : AliasedMarkedDistribution
      h r i sourceBody sourceEnv a displayEnv c negativeEnv)
    (joint : Joint h r) :
    ∃ table, GlobalFiniteTable h query.core.positive query.core.negative
      query.core.bound table ∧ ¬ mark table a displayEnv := by
  obtain ⟨table,actual⟩ := joint _ _ query.core.live query.core.bound
  exact ⟨table,actual,query.excludes actual⟩

#print axioms aliasedMarkedDistribution
#print axioms AliasedMarkedDistribution.excludes
#print axioms AliasedMarkedDistribution.withSupport
#print axioms AliasedMarkedDistribution.realize
end LTF.RULES.RankTail
