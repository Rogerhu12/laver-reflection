import LTF.RULES.RankTailJoint
import LTF.RULES.RankTailDeny
import LTF.RULES.RankTailInstCounter
import LTF.RULES.DistRank

/-! A positive distribution major and an actual negative marker for
the minor universal give one strictly lower persistent support.
Every joint table for that support makes the same fresh antecedent
false. A merely false table bit is never used as a negative marker. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r q i j a b c e f e' f' x key p s u v : M}

/-- Raising the allowed support bound preserves the actual closed
mask extensions, not only the finite seed. -/
theorem RankedLive.raise (source : RankedLive h q p s) (small : le q r) :
    RankedLive h r p s := by
  intro challenge
  obtain ⟨yes,no,mask,keep,closed⟩ := source challenge
  exact ⟨yes,no,mask,keep,fun d g hit => (closed d g hit).mono small⟩

private theorem releaseHeads (wf : WF b)
    (first : Key.Graph (num 0) e (atom 4 i b) key)
    (second : Key.Graph (num 0) f (atom 4 j c) key)
    (left : Next e i x e') (right : Next f j x f') :
    ∃ bodyKey, Key.Graph (num 0) e' b bodyKey ∧
      Key.Graph (num 0) f' c bodyKey := by
  have binders := Patch.sameBinder first second
  subst j
  obtain ⟨scope,bodyKey,rfl,adds,firstBody⟩ := first.all
  obtain ⟨d,otherScope,same,otherAdds,secondBody⟩ := second.outputAll
  have bodies : c = d := (pair_inj (pair_inj (pair_inj same).2).2).1
  subst d
  have aligned := secondBody.changeScope
    (fun n => (otherAdds n).trans (adds n).symm)
  obtain ⟨leftKey,leftGraph⟩ := Key.total e' b (num 0)
  obtain ⟨rightKey,rightGraph⟩ := Key.total f' c (num 0)
  have equal := Key.release wf adds left.1 right.1
    firstBody aligned leftGraph rightGraph
  exact ⟨leftKey,leftGraph,equal.symm ▸ rightGraph⟩

/-- The two body certificates refer to one actual witness and one
persistent support. The root condition is connected by a genuine
raw freshness equality of keys. -/
structure MarkedDistribution (h r i a b c e f : M) where
  witness : M
  leftEnv : M
  rightEnv : M
  positive : M
  negative : M
  bound : M
  bodyKey : M
  conditionKey : M
  domain : names h witness
  selected : chart selector i c f witness
  leftNext : Next e i witness leftEnv
  rightNext : Next f i witness rightEnv
  rootAdmitted : Assignment.Admissible (names h) e
  leftAdmitted : Assignment.Admissible (names h) leftEnv
  rightAdmitted : Assignment.Admissible (names h) rightEnv
  antecedentWF : WF a
  targetWF : WF b
  aliasWF : WF c
  live : RankedLive h r positive negative
  majorForce : LocalForces positive negative (atom 3 a b) leftEnv True
  counterForce : LocalForces positive negative c rightEnv False
  targetGraph : Key.Graph (num 0) leftEnv b bodyKey
  aliasGraph : Key.Graph (num 0) rightEnv c bodyKey
  rootGraph : Key.Graph (num 0) e a conditionKey
  changedGraph : Key.Graph (num 0) leftEnv a conditionKey
  majorSmall : lt (pair (atom 3 a b) leftEnv) bound
  targetSmall : lt (pair b leftEnv) bound
  aliasSmall : lt (pair c rightEnv) bound
  rootSmall : lt (pair a e) bound
  changedSmall : lt (pair a leftEnv) bound

/-- Both Boolean facts and both assignment comparisons are read from
the same pair-coded table. No separate completion is reselected. -/
theorem MarkedDistribution.excludes
    (query : MarkedDistribution h r i a b c e f) {t : M}
    (table : GlobalFiniteTable h query.positive query.negative query.bound t) :
    ¬ mark t a e := by
  intro condition
  have atUpdate : mark t a query.leftEnv :=
    (table.2 a e a query.leftEnv query.conditionKey
      query.rootSmall query.changedSmall query.antecedentWF query.antecedentWF
      query.rootAdmitted query.leftAdmitted query.rootGraph query.changedGraph).mp condition
  have major : mark t (atom 3 a b) query.leftEnv :=
    (table.forces query.leftAdmitted query.majorSmall query.majorForce).mpr trivial
  have noAlias : ¬ mark t c query.rightEnv := fun yes =>
    (table.forces query.rightAdmitted query.aliasSmall query.counterForce).mp yes
  obtain ⟨row,good,matching⟩ :=
    table.1 (atom 3 a b) query.leftEnv query.leftAdmitted query.majorSmall
  have leftSmall : lt a (S (atom 3 a b)) :=
    lt_trans (Choice.leftSmall 3 a b) (lt_succ_self (atom 3 a b))
  have rightSmall : lt b (S (atom 3 a b)) :=
    lt_trans (Choice.rightSmall 3 a b) (lt_succ_self (atom 3 a b))
  have target : mark t b query.leftEnv :=
    (matching b rightSmall).mp
      ((good.1.imp (lt_succ_self (atom 3 a b))).mp
        ((matching (atom 3 a b) (lt_succ_self (atom 3 a b))).mpr major)
        ((matching a leftSmall).mpr atUpdate))
  exact noAlias
    ((table.2 b query.leftEnv c query.rightEnv query.bodyKey
      query.targetSmall query.aliasSmall query.targetWF query.aliasWF
      query.leftAdmitted query.rightAdmitted query.targetGraph query.aliasGraph).mp target)

/-- The only completion premise here is the actual lower-rank
induction hypothesis. The resulting table and its false condition
are obtained together. -/
theorem MarkedDistribution.realize
    (query : MarkedDistribution h r i a b c e f) (joint : Joint h r) :
    ∃ t, GlobalFiniteTable h query.positive query.negative query.bound t ∧
      ¬ mark t a e := by
  obtain ⟨t,table⟩ := joint _ _ query.live query.bound
  exact ⟨t,table,query.excludes table⟩

private theorem fiveBound (v w x y z : M) :
    ∃ bound, lt v bound ∧ lt w bound ∧ lt x bound ∧ lt y bound ∧ lt z bound := by
  let tail := add y z
  let middle := add x tail
  let rest := add w middle
  let total := add v rest
  have first : le v total := le_add_right v rest
  have restSmall : le rest total := le_add_left v rest
  have second : le w total :=
    le_trans (le_add_right w middle) restSmall
  have middleSmall : le middle total :=
    le_trans (le_add_left w middle) restSmall
  have third : le x total :=
    le_trans (le_add_right x tail) middleSmall
  have tailSmall : le tail total :=
    le_trans (le_add_left x tail) middleSmall
  have fourth : le y total :=
    le_trans (le_add_right y z) tailSmall
  have fifth : le z total :=
    le_trans (le_add_left y z) tailSmall
  exact ⟨S total,lt_of_le_of_lt first (lt_succ_self total),
    lt_of_le_of_lt second (lt_succ_self total),
    lt_of_le_of_lt third (lt_succ_self total),
    lt_of_le_of_lt fourth (lt_succ_self total),
    lt_of_le_of_lt fifth (lt_succ_self total)⟩

/-- The negative minor may be any actual source spelling of the same
key at a different admitted assignment. Its real fixed witness is
used to query the positive major, then both persistent body supports
are merged below the major's degree. -/
theorem markedDistribution
    (first : Live h p s) (second : Live h u v)
    (major : mark p (atom 4 i (atom 3 a b)) e)
    (minor : mark v (atom 4 j c) f)
    (wa : WF a) (wb : WF b) (fresh : Absent i a)
    (rank : Degree (atom 4 i (atom 3 a b)) r)
    (admittedRoot : Assignment.Admissible (names h) e)
    (admittedAlias : Assignment.Admissible (names h) f)
    (targetGraph : Key.Graph (num 0) e (atom 4 i b) key)
    (aliasGraph : Key.Graph (num 0) f (atom 4 j c) key) :
    Nonempty (MarkedDistribution h r i a b c e f) := by
  have binders := Patch.sameBinder targetGraph aliasGraph
  subst j
  have wc : WF c := NormImages.wfAll (second.formed (.inr minor))
  obtain ⟨targetDegree,targetRank⟩ := KeyDegree.total (atom 4 i b)
  obtain ⟨aliasDegree,aliasRank⟩ := KeyDegree.total (atom 4 i c)
  have equalDegrees := Key.measureCoincide (RawTree.wfAllIntro i wb)
    targetGraph aliasGraph targetRank aliasRank
  have targetLower := DistRank.targetBelow rank targetRank
  have aliasLower : lt aliasDegree r := by
    rwa [equalDegrees] at targetLower
  obtain ⟨witness,domain,selected,rightEnv,rightNext,
      negativeYes,negativeNo,negativeLive,counterForce⟩ :=
    negativeBody second minor aliasRank
  obtain ⟨leftEnv,leftNext⟩ := Choice.nextExists e i witness
  obtain ⟨positiveYes,positiveNo,positiveLive,majorForce⟩ :=
    positiveBody first major rank domain leftNext
  obtain ⟨yes,no,live,keepPositive,keepNegative⟩ :=
    positiveLive.merge (negativeLive.raise (.inl aliasLower))
  obtain ⟨bodyKey,bodyGraph,counterGraph⟩ :=
    releaseHeads wb targetGraph aliasGraph leftNext rightNext
  obtain ⟨conditionKey,conditionGraph⟩ := Key.total e a (num 0)
  obtain ⟨changedKey,changedGraph⟩ := Key.total leftEnv a (num 0)
  have sameCondition :=
    Key.absentChange wa fresh leftNext.1 conditionGraph changedGraph
  obtain ⟨bound,majorSmall,targetSmall,aliasSmall,rootSmall,changedSmall⟩ :=
    fiveBound (pair (atom 3 a b) leftEnv) (pair b leftEnv)
      (pair c rightEnv) (pair a e) (pair a leftEnv)
  exact ⟨{
    witness := witness
    leftEnv := leftEnv
    rightEnv := rightEnv
    positive := yes
    negative := no
    bound := bound
    bodyKey := bodyKey
    conditionKey := conditionKey
    domain := domain
    selected := selected
    leftNext := leftNext
    rightNext := rightNext
    rootAdmitted := admittedRoot
    leftAdmitted := Assignment.preserves admittedRoot domain leftNext.1
    rightAdmitted := Assignment.preserves admittedAlias domain rightNext.1
    antecedentWF := wa
    targetWF := wb
    aliasWF := wc
    live := live
    majorForce := majorForce.mono keepPositive
    counterForce := counterForce.mono keepNegative
    targetGraph := bodyGraph
    aliasGraph := counterGraph
    rootGraph := conditionGraph
    changedGraph := sameCondition.symm ▸ changedGraph
    majorSmall := majorSmall
    targetSmall := targetSmall
    aliasSmall := aliasSmall
    rootSmall := rootSmall
    changedSmall := changedSmall
  }⟩

/-- Arbitrary previously fixed lower support can be retained in the
same witness. This does not preserve an arbitrary table's truth bits;
it preserves the actual signed persistent support. -/
theorem MarkedDistribution.withSupport
    (query : MarkedDistribution h r i a b c e f)
    (base : RankedLive h r p s) :
    ∃ yes no, RankedLive h r yes no ∧ Free.Includes p s yes no ∧
      ∀ t, GlobalFiniteTable h yes no query.bound t → ¬ mark t a e := by
  obtain ⟨yes,no,live,keepQuery,keepBase⟩ := query.live.merge base
  exact ⟨yes,no,live,keepBase,fun t table => query.excludes (table.pull keepQuery)⟩

#print axioms RankedLive.raise
#print axioms markedDistribution
#print axioms MarkedDistribution.excludes
#print axioms MarkedDistribution.withSupport
end LTF.RULES.RankTail
