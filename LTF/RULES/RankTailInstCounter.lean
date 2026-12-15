import LTF.RULES.RankTailPatch

/-! A false raw instance after the critical patch yields a concrete
lower-degree query. The named substitution is read through the actual
lookup and least update. No false Boolean bit is promoted to a
negative semantic certificate. All update bounds are chosen before
the candidate reading or the failed rule is selected. -/
namespace LTF.RULES.RankTail.Patch
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF Safe Subst Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {i j rootBody a d rootEnv aliasEnv updated value key chosen x y : M}

theorem sameBinder
    (root : Key.Graph (num 0) rootEnv (atom 4 i rootBody) chosen)
    (other : Key.Graph (num 0) aliasEnv (atom 4 x a) chosen) : i = x := by
  obtain ⟨u,q,left,_,_⟩ := root.all
  obtain ⟨v,t,right,_,_⟩ := other.all
  exact Key.bound_inj (pair_inj (pair_inj (left.symm.trans right)).2).1

/-- One named raw instance of any source spelling of the head key
reads the original head's actual body at the same assigned value. -/
theorem instantiateAlias (wfRoot : WF rootBody) (wfAlias : WF a)
    (root : Key.Graph (num 0) rootEnv (atom 4 i rootBody) chosen)
    (other : Key.Graph (num 0) aliasEnv (atom 4 x a) chosen)
    (safe : Safe x y a) (sub : Subst x y a d)
    (lookup : Lookup aliasEnv y value) (next : Next rootEnv i value updated) :
    ∃ key, Key.Graph (num 0) updated rootBody key ∧
      Key.Graph (num 0) aliasEnv d key := by
  have binders := sameBinder root other
  subst x
  obtain ⟨scope,bodyKey,rfl,adds,rootBodyGraph⟩ := root.all
  obtain ⟨b,otherScope,same,otherAdds,aliasBodyGraph⟩ := other.outputAll
  have bodies : a = b := (pair_inj (pair_inj (pair_inj same).2).2).1
  subst b
  have aligned := aliasBodyGraph.changeScope
    (fun j => (otherAdds j).trans (adds j).symm)
  obtain ⟨aliasUpdated,aliasNext⟩ := Choice.nextExists aliasEnv i value
  obtain ⟨q,rootValue⟩ := Key.total updated rootBody (num 0)
  obtain ⟨t,aliasValue⟩ := Key.total aliasUpdated a (num 0)
  obtain ⟨u,targetValue⟩ := Key.total aliasEnv d (num 0)
  have common := Key.release wfRoot adds next.1 aliasNext.1
    rootBodyGraph aligned rootValue aliasValue
  have replaced := Key.substituted wfAlias safe sub
    ⟨value,lookup,aliasNext.1⟩ aliasValue targetValue
  have equal : q = u := common.trans replaced
  exact ⟨q,rootValue,equal.symm ▸ targetValue⟩

structure InstanceCounter (P : M → Prop)
    (h r bound witnessBound i body rootEnv aliasEnv y target : M) where
  value : M
  updated : M
  key : M
  lookup : Lookup aliasEnv y value
  domain : names h value
  valueSmall : lt value witnessBound
  next : Next rootEnv i value updated
  admitted : Assignment.Admissible (names h) updated
  small : lt (pair body updated) bound
  member : RankSlice.Family r body
  targetMember : RankSlice.Family r target
  bodyGraph : Key.Graph (num 0) updated body key
  targetGraph : Key.Graph (num 0) aliasEnv target key
  falseBody : ¬ Read P body updated
  falseTarget : ¬ Read P target aliasEnv

theorem instanceCounterBox (cut : M) :
    ∃ bound, ∀ (P : M → Prop), Definable P →
      ∀ h r i body rootEnv x y a d aliasEnv chosen,
      WF body → Degree (atom 4 i body) r →
      Key.Graph (num 0) rootEnv (atom 4 i body) chosen →
      WF a → Safe x y a → Subst x y a d →
      Assignment.Admissible (names h) rootEnv →
      Assignment.Admissible (names h) aliasEnv →
      lt (pair (atom 4 i body) rootEnv) cut →
      lt (pair (atom 4 x a) aliasEnv) cut →
      Read P (KeyTruth.instCode x a d) aliasEnv →
      ¬ Read (Terminal P r chosen) (KeyTruth.instCode x a d) aliasEnv →
      Nonempty (InstanceCounter P h r bound (prefixWitnessLimit cut)
        i body rootEnv aliasEnv y d) := by
  obtain ⟨bound,bounded⟩ := queryBox cut
  refine ⟨bound,?_⟩
  intro P predicate h r i body rootEnv x y a d aliasEnv chosen
    wfRoot rank root wfAlias safe sub admittedRoot admittedAlias
    smallRoot smallAlias old failed
  obtain ⟨other,targetMember,falseTarget⟩ :=
    instanceFailure predicate (RawTree.wfAllIntro i wfRoot) rank root
      wfAlias safe sub old failed
  have binders := sameBinder root other
  subst x
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup aliasEnv y
  obtain ⟨updated,next⟩ := Choice.nextExists rootEnv i value
  obtain ⟨aliasUpdated,aliasNext⟩ := Choice.nextExists aliasEnv i value
  have selected := Tower.available i a aliasEnv y value lookup
  have limits := bounded i body a rootEnv aliasEnv
    smallRoot smallAlias value selected updated aliasUpdated next aliasNext
  obtain ⟨key,bodyGraph,targetGraph⟩ :=
    instantiateAlias wfRoot wfAlias root other safe sub lookup next
  have domain : names h value := admittedAlias y value lookup
  obtain ⟨s,bodyRank⟩ := KeyDegree.total body
  have member : RankSlice.Family r body :=
    ⟨wfRoot,s,bodyRank,KeyDegree.forallBody wfRoot rank bodyRank⟩
  refine ⟨{
    value := value
    updated := updated
    key := key
    lookup := lookup
    domain := domain
    valueSmall := limits.1
    next := next
    admitted := Assignment.preserves admittedRoot domain next.1
    small := limits.2.1
    member := member
    targetMember := targetMember
    bodyGraph := bodyGraph
    targetGraph := targetGraph
    falseBody := ?_
    falseTarget := falseTarget
  }⟩
  intro yes
  exact falseTarget ((readAt targetGraph).mpr ((readAt bodyGraph).mp yes))

/-- The original Boolean condition is carried to the very same
actual counterquery when its binder is genuinely absent. -/
theorem InstanceCounter.condition {P : M → Prop}
    {h r bound witnessBound i body rootEnv aliasEnv y target c : M}
    (query : InstanceCounter P h r bound witnessBound i body rootEnv aliasEnv y target)
    (wf : WF c) (absent : Absent i c) (yes : Read P c rootEnv) :
    Read P c query.updated ∧ ¬ Read P body query.updated :=
  ⟨(fresh wf absent query.next.1).mp yes,query.falseBody⟩

theorem InstanceCounter.deniesImp {P : M → Prop}
    {h r bound witnessBound i body rootEnv aliasEnv y target c : M}
    (query : InstanceCounter P h r bound witnessBound i body rootEnv aliasEnv y target)
    (predicate : Definable P) (wf : WF c) (absent : Absent i c)
    (yes : Read P c rootEnv) : ¬ Read P (atom 3 c body) query.updated := by
  have condition := query.condition wf absent yes
  exact fun major => condition.2
    ((implication predicate c body query.updated).mp major condition.1)

#print axioms instantiateAlias
#print axioms InstanceCounter.deniesImp
#print axioms instanceCounterBox
end LTF.RULES.RankTail.Patch
