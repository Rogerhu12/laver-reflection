import LTF.RULES.RankTailFiniteMarked
import LTF.RULES.MultiArchiveMax

/-! Conditional instantiation and self consequents in one actual
lower table. A true antecedent is transported inside that same table;
it is never inserted into the signed support. -/
namespace LTF.RULES.RankTail.ConditionalResponses
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r challenge p s u v cut bound t i sourceBody sourceEnv parentKey
  antecedent body conditionEnv chosen head tail env : M}

theorem tableImplication {a b e : M}
    (table : GlobalFiniteTable h u v bound t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair (atom 3 a b) e) bound) :
    mark t (atom 3 a b) e ↔ (mark t a e → mark t b e) := by
  obtain ⟨localCode,checked,matching⟩ := table.1 (atom 3 a b) e admitted small
  have top := lt_succ_self (atom 3 a b)
  have left := lt_trans (Choice.leftSmall 3 a b) top
  have right := lt_trans (Choice.rightSmall 3 a b) top
  exact (matching (atom 3 a b) top).symm.trans
    (((checked.1.1 (atom 3 a b) top a).2 b rfl).trans
      (imp_congr (matching a left) (matching b right)))

theorem tableFresh {a e f x value : M}
    (table : GlobalFiniteTable h u v bound t)
    (wf : WF a) (absent : Absent x a)
    (change : Assignment.Change e x value f)
    (firstAdmitted : Assignment.Admissible (names h) e)
    (secondAdmitted : Assignment.Admissible (names h) f)
    (firstSmall : lt (pair a e) bound) (secondSmall : lt (pair a f) bound) :
    mark t a e ↔ mark t a f := by
  obtain ⟨key,first⟩ := Key.total e a (num 0)
  obtain ⟨other,second⟩ := Key.total f a (num 0)
  have same := Key.absentChange wf absent change first second
  exact table.2 a e a f key firstSmall secondSmall wf wf
    firstAdmitted secondAdmitted first (same.symm ▸ second)

/-- The actual positive source may have another formula spelling
and assignment from the displayed distribution major. Their updated
bodies are aligned by releaseHeads before the Boolean implication is
used. The antecedent remains a bit of this very table. -/
theorem parentConsequent {value sourceUpdate conditionUpdate : M}
    (source : Mask h challenge p s)
    (marked : mark p (atom 4 i sourceBody) sourceEnv)
    (rank : Degree (atom 4 i sourceBody) r)
    (wa : WF antecedent) (wb : WF body) (absent : Absent i antecedent)
    (sourceAdmitted : Assignment.Admissible (names h) sourceEnv)
    (conditionAdmitted : Assignment.Admissible (names h) conditionEnv)
    (domain : names h value)
    (allowed : lt value challenge ∨ Choice.chart selector i sourceBody sourceEnv value)
    (sourceNext : Next sourceEnv i value sourceUpdate)
    (conditionNext : Next conditionEnv i value conditionUpdate)
    (sourceGraph : Key.Graph (num 0) sourceEnv (atom 4 i sourceBody) parentKey)
    (parentGraph : Key.Graph (num 0) conditionEnv
      (atom 4 i (atom 3 antecedent body)) parentKey)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (table : GlobalFiniteTable h u v bound t)
    (firstSmall : lt (pair antecedent conditionEnv) bound)
    (sourceSmall : lt (pair sourceBody sourceUpdate) bound)
    (conditionSmall : lt (pair (atom 3 antecedent body) conditionUpdate) bound)
    (condition : mark t antecedent conditionEnv) : mark t body conditionUpdate := by
  have sourceTyped := Assignment.preserves sourceAdmitted domain sourceNext.1
  have conditionTyped := Assignment.preserves conditionAdmitted domain conditionNext.1
  have sourceWF : WF sourceBody := NormImages.wfAll (source.formed (.inl marked))
  have response := FiniteResponses.parentResponse source marked rank sourceAdmitted domain
    allowed sourceNext left right table sourceSmall
  obtain ⟨bodyKey,firstGraph,secondGraph⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads sourceWF sourceGraph parentGraph
      sourceNext conditionNext
  have displayed := (table.2 sourceBody sourceUpdate
    (atom 3 antecedent body) conditionUpdate bodyKey sourceSmall conditionSmall
    sourceWF (RawTree.wfImpIntro wa wb) sourceTyped conditionTyped firstGraph secondGraph).mp response
  have smaller : lt (pair antecedent conditionUpdate) bound :=
    MultiArchiveMax.pointSmall (.inl (Choice.leftSmall 3 antecedent body)) conditionSmall
  have moved := (tableFresh table wa absent conditionNext.1 conditionAdmitted conditionTyped
    firstSmall smaller).mp condition
  exact (tableImplication table conditionTyped conditionSmall).mp displayed moved

private theorem recordBounds
    (small : lt (pair head (pair tail env)) cut) :
    lt (pair head env) (pair cut cut) ∧ lt (pair tail env) cut := by
  have first := lt_trans (fst_lt_pair head (pair tail env)) small
  have rest := lt_trans (snd_lt_pair head (pair tail env)) small
  have last := lt_trans (snd_lt_pair tail env) rest
  exact ⟨pair_lt_pair first last,rest⟩

theorem instanceTail {x y a d : M}
    (box : Windows.Box (pair cut cut) bound) (room : le cut bound)
    (large : le (prefixWitnessLimit (pair cut cut)) challenge)
    (source : Mask h challenge p s)
    (marked : mark p (atom 4 i sourceBody) sourceEnv)
    (rank : Degree (atom 4 i sourceBody) r)
    (sourceAdmitted : Assignment.Admissible (names h) sourceEnv)
    (smallSource : lt (pair (atom 4 i sourceBody) sourceEnv) cut)
    (sourceGraph : Key.Graph (num 0) sourceEnv (atom 4 i sourceBody) parentKey)
    (wa : WF antecedent) (wb : WF body) (absent : Absent i antecedent)
    (conditionAdmitted : Assignment.Admissible (names h) conditionEnv)
    (smallMajor : lt (pair (atom 4 i (atom 3 antecedent body))
      (pair (atom 3 antecedent (atom 4 i body)) conditionEnv)) cut)
    (parentGraph : Key.Graph (num 0) conditionEnv
      (atom 4 i (atom 3 antecedent body)) parentKey)
    (targetGraph : Key.Graph (num 0) conditionEnv (atom 4 i body) chosen)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (table : GlobalFiniteTable h u v bound t)
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (admitted : Assignment.Admissible (names h) env)
    (smallRow : lt (pair (atom 4 x a) (pair d env)) cut)
    (otherGraph : Key.Graph (num 0) env (atom 4 x a) chosen)
    (condition : mark t antecedent conditionEnv) : mark t d env := by
  have binders := Patch.sameBinder targetGraph otherGraph
  subst x
  have sourceBound : lt (pair (atom 4 i sourceBody) sourceEnv) (pair cut cut) :=
    lt_trans smallSource (fst_lt_pair cut cut)
  have majorPoints := recordBounds smallMajor
  have points := recordBounds smallRow
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup env y
  have domain : names h value := admitted y value lookup
  obtain ⟨sourceUpdate,sourceNext⟩ := Choice.nextExists sourceEnv i value
  obtain ⟨conditionUpdate,conditionNext⟩ := Choice.nextExists conditionEnv i value
  obtain ⟨other,otherNext⟩ := Choice.nextExists env i value
  have selected := Tower.available i a env y value lookup
  have sourceLimits := box i sourceBody a sourceEnv env sourceBound points.1
    value selected sourceUpdate other sourceNext otherNext
  have conditionLimits := box i (atom 3 antecedent body) a conditionEnv env majorPoints.1 points.1
    value selected conditionUpdate other conditionNext otherNext
  have firstSmall : lt (pair antecedent conditionEnv) bound :=
    lt_of_lt_of_le
      (MultiArchiveMax.pointSmall
        (.inl (Choice.leftSmall 3 antecedent (atom 4 i body))) majorPoints.2) room
  have yes := parentConsequent source marked rank wa wb absent sourceAdmitted conditionAdmitted
    domain (.inl (lt_of_lt_of_le sourceLimits.1 large)) sourceNext conditionNext
    sourceGraph parentGraph left right table firstSmall sourceLimits.2.1 conditionLimits.2.1 condition
  obtain ⟨key,bodyGraph,resultGraph⟩ :=
    Patch.instantiateAlias wb wf targetGraph otherGraph safe sub lookup conditionNext
  have bodySmall : lt (pair body conditionUpdate) bound :=
    MultiArchiveMax.pointSmall (.inl (Choice.rightSmall 3 antecedent body)) conditionLimits.2.1
  have same := table.2 body conditionUpdate d env key bodySmall
    (lt_of_lt_of_le points.2 room) wb (RawTree.substWF wf sub)
    (Assignment.preserves conditionAdmitted domain conditionNext.1) admitted bodyGraph resultGraph
  exact same.mp yes

theorem selfTail {x a : M}
    (box : Windows.Box (pair cut cut) bound) (room : le cut bound)
    (large : le (prefixWitnessLimit (pair cut cut)) challenge)
    (source : Mask h challenge p s)
    (marked : mark p (atom 4 i sourceBody) sourceEnv)
    (rank : Degree (atom 4 i sourceBody) r)
    (sourceAdmitted : Assignment.Admissible (names h) sourceEnv)
    (smallSource : lt (pair (atom 4 i sourceBody) sourceEnv) cut)
    (sourceGraph : Key.Graph (num 0) sourceEnv (atom 4 i sourceBody) parentKey)
    (wa : WF antecedent) (wb : WF body) (absent : Absent i antecedent)
    (conditionAdmitted : Assignment.Admissible (names h) conditionEnv)
    (smallMajor : lt (pair (atom 4 i (atom 3 antecedent body))
      (pair (atom 3 antecedent (atom 4 i body)) conditionEnv)) cut)
    (parentGraph : Key.Graph (num 0) conditionEnv
      (atom 4 i (atom 3 antecedent body)) parentKey)
    (targetGraph : Key.Graph (num 0) conditionEnv (atom 4 i body) chosen)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (table : GlobalFiniteTable h u v bound t)
    (wf : WF a) (admitted : Assignment.Admissible (names h) env)
    (smallRow : lt (pair (atom 4 x a) (pair a env)) cut)
    (otherGraph : Key.Graph (num 0) env (atom 4 x a) chosen)
    (condition : mark t antecedent conditionEnv) : mark t a env := by
  have binders := Patch.sameBinder targetGraph otherGraph
  subst x
  have sourceBound : lt (pair (atom 4 i sourceBody) sourceEnv) (pair cut cut) :=
    lt_trans smallSource (fst_lt_pair cut cut)
  have majorPoints := recordBounds smallMajor
  have points := recordBounds smallRow
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup env i
  have domain : names h value := admitted i value lookup
  obtain ⟨sourceUpdate,sourceNext⟩ := Choice.nextExists sourceEnv i value
  obtain ⟨conditionUpdate,conditionNext⟩ := Choice.nextExists conditionEnv i value
  obtain ⟨other,otherNext⟩ := Choice.nextExists env i value
  have selected := Tower.available i a env i value lookup
  have sourceLimits := box i sourceBody a sourceEnv env sourceBound points.1
    value selected sourceUpdate other sourceNext otherNext
  have conditionLimits := box i (atom 3 antecedent body) a conditionEnv env majorPoints.1 points.1
    value selected conditionUpdate other conditionNext otherNext
  have firstSmall : lt (pair antecedent conditionEnv) bound :=
    lt_of_lt_of_le
      (MultiArchiveMax.pointSmall
        (.inl (Choice.leftSmall 3 antecedent (atom 4 i body))) majorPoints.2) room
  have yes := parentConsequent source marked rank wa wb absent sourceAdmitted conditionAdmitted
    domain (.inl (lt_of_lt_of_le sourceLimits.1 large)) sourceNext conditionNext
    sourceGraph parentGraph left right table firstSmall sourceLimits.2.1 conditionLimits.2.1 condition
  obtain ⟨scope,protectedKey,rfl,adds,bodyGraph⟩ := targetGraph.all
  obtain ⟨otherBody,otherScope,equal,otherAdds,aliasBodyGraph⟩ := otherGraph.outputAll
  have bodies : a = otherBody := (pair_inj (pair_inj (pair_inj equal).2).2).1
  subst otherBody
  have moved := aliasBodyGraph.changeScope
    (fun index => (otherAdds index).trans (adds index).symm)
  have own : Assignment.Change env i value env :=
    ⟨lookup,fun _ _ _ read => read⟩
  obtain ⟨key,first⟩ := Key.total conditionUpdate body (num 0)
  obtain ⟨otherKey,second⟩ := Key.total env a (num 0)
  have common := Key.release wb adds conditionNext.1 own bodyGraph moved first second
  have bodySmall : lt (pair body conditionUpdate) bound :=
    MultiArchiveMax.pointSmall (.inl (Choice.rightSmall 3 antecedent body)) conditionLimits.2.1
  have same := table.2 body conditionUpdate a env key bodySmall
    (lt_of_lt_of_le points.2 room) wb wf
    (Assignment.preserves conditionAdmitted domain conditionNext.1) admitted first (common.symm ▸ second)
  exact same.mp yes

theorem directTail
    (box : Windows.Box (pair cut cut) bound) (room : le cut bound)
    (large : le (prefixWitnessLimit (pair cut cut)) challenge)
    (source : Mask h challenge p s)
    (marked : mark p (atom 4 i sourceBody) sourceEnv)
    (rank : Degree (atom 4 i sourceBody) r)
    (sourceAdmitted : Assignment.Admissible (names h) sourceEnv)
    (smallSource : lt (pair (atom 4 i sourceBody) sourceEnv) cut)
    (sourceGraph : Key.Graph (num 0) sourceEnv (atom 4 i sourceBody) parentKey)
    (wa : WF antecedent) (wb : WF body) (absent : Absent i antecedent)
    (conditionAdmitted : Assignment.Admissible (names h) conditionEnv)
    (smallMajor : lt (pair (atom 4 i (atom 3 antecedent body))
      (pair (atom 3 antecedent (atom 4 i body)) conditionEnv)) cut)
    (parentGraph : Key.Graph (num 0) conditionEnv
      (atom 4 i (atom 3 antecedent body)) parentKey)
    (targetGraph : Key.Graph (num 0) conditionEnv (atom 4 i body) chosen)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (table : GlobalFiniteTable h u v bound t)
    (law : FiniteResponses.Direct head tail)
    (admitted : Assignment.Admissible (names h) env)
    (smallRow : lt (pair head (pair tail env)) cut)
    (otherGraph : Key.Graph (num 0) env head chosen)
    (condition : mark t antecedent conditionEnv) : mark t tail env := by
  rcases law with ⟨x,y,a,rfl,wf,safe,sub⟩ | ⟨x,a,rfl,rfl,wf⟩
  · exact instanceTail box room large source marked rank sourceAdmitted smallSource sourceGraph
      wa wb absent conditionAdmitted smallMajor parentGraph targetGraph left right table
      wf safe sub admitted smallRow otherGraph condition
  · exact selfTail box room large source marked rank sourceAdmitted smallSource sourceGraph
      wa wb absent conditionAdmitted smallMajor parentGraph targetGraph left right table
      wf admitted smallRow otherGraph condition

/-- The table is chosen once, before every displayed parent, alias,
and consequent. All original row records and source points are in the
fixed cut selected before the response Mask. -/
theorem prepare {top : M}
    (lowerJoint : ∀ q, lt q top → Joint h q) (cut requested : M) :
    ∃ bound b, le cut bound ∧ le requested b ∧
      ∀ r, lt r top → ∀ p s u v, Mask h b p s →
        RankSlice.Slice p r u → RankSlice.Slice s r v →
        ∃ t, GlobalFiniteTable h u v bound t ∧
          ∀ i sourceBody sourceEnv parentKey,
            mark p (atom 4 i sourceBody) sourceEnv →
            Degree (atom 4 i sourceBody) r →
            Assignment.Admissible (names h) sourceEnv →
            lt (pair (atom 4 i sourceBody) sourceEnv) cut →
            Key.Graph (num 0) sourceEnv (atom 4 i sourceBody) parentKey →
            ∀ antecedent body conditionEnv chosen,
              WF antecedent → WF body → Absent i antecedent →
              Assignment.Admissible (names h) conditionEnv →
              lt (pair (atom 4 i (atom 3 antecedent body))
                (pair (atom 3 antecedent (atom 4 i body)) conditionEnv)) cut →
              Key.Graph (num 0) conditionEnv
                (atom 4 i (atom 3 antecedent body)) parentKey →
              Key.Graph (num 0) conditionEnv (atom 4 i body) chosen →
              ∀ head tail env, FiniteResponses.Direct head tail →
                Assignment.Admissible (names h) env →
                lt (pair head (pair tail env)) cut →
                Key.Graph (num 0) env head chosen →
                mark t antecedent conditionEnv → mark t tail env := by
  obtain ⟨bound,b,room,enough,box,large,ready⟩ :=
    FiniteMarked.prepare lowerJoint cut requested
  refine ⟨bound,b,room,enough,?_⟩
  intro r smaller p s u v source left right
  obtain ⟨t,table⟩ := ready r smaller p s u v source left right
  refine ⟨t,table,?_⟩
  intro i sourceBody sourceEnv parentKey marked rank sourceAdmitted smallSource sourceGraph
    antecedent body conditionEnv chosen wa wb absent conditionAdmitted smallMajor parentGraph targetGraph
    head tail env law admitted smallRow otherGraph condition
  exact directTail box room large source marked rank sourceAdmitted smallSource sourceGraph
    wa wb absent conditionAdmitted smallMajor parentGraph targetGraph left right table
    law admitted smallRow otherGraph condition

#print axioms tableImplication
#print axioms tableFresh
#print axioms parentConsequent
#print axioms instanceTail
#print axioms selfTail
#print axioms prepare
end LTF.RULES.RankTail.ConditionalResponses
