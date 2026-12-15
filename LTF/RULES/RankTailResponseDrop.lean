import LTF.RULES.RankTailResponsePatch
import LTF.RULES.RankTailFiniteCut
import LTF.RULES.RankTailMajorWindow

/-! A changed instantiation or self consequent at a real positive
parent forces a concrete lower-major bad row. The new slice signs
come from the actual recoded response candidate. No complete logical
family, or validity of all lower rows, is assumed of the patch. -/
namespace LTF.RULES.RankTail.ResponseDrop
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h e boundary cutoff : M}

structure Failure (P : M → Prop) (h e boundary cutoff : M) where
  code : M
  head : M
  tail : M
  degree : M
  law : FiniteCut.Clause head tail
  display : code = atom 3 head tail ∨ code = head
  headBound : le head code
  tailBound : lt tail code
  small : lt code cutoff
  rank : Degree head degree
  lower : lt degree boundary
  positive : Truncate.Read P head e
  negative : ¬ Truncate.Read P tail e
  failedAt : ¬ MajorWindow.ValidAt P h degree code e

theorem Failure.recordBound {limit : M}
    (failure : Failure P h e boundary cutoff)
    (small : lt (pair failure.code e) limit) :
    lt (pair failure.head (pair failure.tail e)) (pair limit (pair limit limit)) := by
  have codeSmall := lt_trans (fst_lt_pair failure.code e) small
  exact pair_lt_pair
    (lt_of_le_of_lt failure.headBound codeSmall)
    (pair_lt_pair (lt_trans failure.tailBound codeSmall)
      (lt_trans (snd_lt_pair failure.code e) small))

theorem Failure.tailHull (failure : Failure P h e boundary cutoff) :
    RankBoolean.Hull failure.degree failure.tail :=
  failure.law.lower failure.rank

/-- Failure of the three lower-row obligations is expanded into
one actual checker clause at the same literal query cutoff. -/
theorem extract (predicate : Definable P)
    (admitted : Assignment.Admissible (names h) e)
    (blocked : Truncate.LowInstances P e boundary cutoff →
      Truncate.LowDistribution P e boundary cutoff →
      Truncate.LowSelf P e boundary cutoff → False) :
    Nonempty (Failure P h e boundary cutoff) := by
  apply Classical.byContradiction
  intro absent
  have instances : Truncate.LowInstances P e boundary cutoff := by
    intro x y a d q small wf safe sub rank lower
    apply Classical.byContradiction
    intro denied
    have yes : Truncate.Read P (atom 4 x a) e := by
      apply Classical.byContradiction
      intro no
      exact denied ((Truncate.implication predicate (atom 4 x a) d e).mpr
        (fun yes => (no yes).elim))
    have no : ¬ Truncate.Read P d e := fun hit =>
      denied ((Truncate.implication predicate (atom 4 x a) d e).mpr (fun _ => hit))
    apply absent
    exact ⟨{
      code := KeyTruth.instCode x a d
      head := atom 4 x a
      tail := d
      degree := q
      law := .inl ⟨x,y,a,rfl,wf,safe,sub⟩
      display := .inl rfl
      headBound := .inl (Choice.leftSmall 3 (atom 4 x a) d)
      tailBound := Choice.rightSmall 3 (atom 4 x a) d
      small := small
      rank := rank
      lower := lower
      positive := yes
      negative := no
      failedAt := fun valid => denied ((valid admitted).1 x y a d rfl wf safe sub rank)
    }⟩
  have distributions : Truncate.LowDistribution P e boundary cutoff := by
    intro i a b q wa wb fresh small rank lower
    apply Classical.byContradiction
    intro denied
    have yes : Truncate.Read P (atom 4 i (atom 3 a b)) e := by
      apply Classical.byContradiction
      intro no
      exact denied ((Truncate.implication predicate
        (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e).mpr
          (fun hit => (no hit).elim))
    have no : ¬ Truncate.Read P (atom 3 a (atom 4 i b)) e := fun hit =>
      denied ((Truncate.implication predicate
        (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e).mpr (fun _ => hit))
    apply absent
    exact ⟨{
      code := DistGeneral.code i a b
      head := atom 4 i (atom 3 a b)
      tail := atom 3 a (atom 4 i b)
      degree := q
      law := .inr (.inl ⟨i,a,b,rfl,rfl,wa,wb,fresh⟩)
      display := .inl rfl
      headBound := .inl (Choice.leftSmall 3
        (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)))
      tailBound := Choice.rightSmall 3
        (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b))
      small := small
      rank := rank
      lower := lower
      positive := yes
      negative := no
      failedAt := fun valid =>
        denied ((valid admitted).2.1 i a b rfl wa wb fresh rank)
    }⟩
  have own : Truncate.LowSelf P e boundary cutoff := by
    intro i a q wf small rank lower yes
    apply Classical.byContradiction
    intro denied
    apply absent
    exact ⟨{
      code := atom 4 i a
      head := atom 4 i a
      tail := a
      degree := q
      law := .inr (.inr ⟨i,a,rfl,rfl,wf⟩)
      display := .inr rfl
      headBound := le_refl _
      tailBound := Choice.rightSmall 4 i a
      small := small
      rank := rank
      lower := lower
      positive := yes
      negative := denied
      failedAt := fun valid => denied ((valid admitted).2.2 i a rfl wf rank yes)
    }⟩
  exact blocked instances distributions own

theorem positiveFailure
    {b p s u v i a sourceEnv value updated : M}
    (source : Mask h b p s)
    (marked : mark p (atom 4 i a) sourceEnv)
    (rank : Degree (atom 4 i a) boundary)
    (allowed : lt value b ∨ Choice.chart selector i a sourceEnv value)
    (domain : names h value) (next : Next sourceEnv i value updated)
    (admitted : Assignment.Admissible (names h) updated)
    (left : RankSlice.Slice p boundary u) (right : RankSlice.Slice s boundary v)
    (predicate : Definable P) (atomic : Truncate.AtomicAt P updated)
    (signs : RowRead.Signs P u v updated (S a))
    (falseBody : ¬ Truncate.Read P a updated) :
    Nonempty (Failure P h updated boundary (S a)) := by
  apply extract predicate admitted
  intro instances distributions own
  exact falseBody (RowRead.positive source marked rank allowed domain next
    left right predicate atomic instances distributions own signs)

theorem directQuery
    {i body sourceEnv head tail aliasEnv sourceKey sourceCut queryBound : M}
    (formed : WF body)
    (first : Key.Graph (num 0) sourceEnv (atom 4 i body) sourceKey)
    (law : FiniteResponses.Direct head tail)
    (admitted : Assignment.Admissible (names h) aliasEnv)
    (second : Key.Graph (num 0) aliasEnv head sourceKey)
    (box : Windows.Box sourceCut queryBound)
    (sourceSmall : lt (pair (atom 4 i body) sourceEnv) sourceCut)
    (aliasSmall : lt (pair head aliasEnv) sourceCut) :
    ∃ value updated bodyKey, names h value ∧ lt value (prefixWitnessLimit sourceCut) ∧
      Next sourceEnv i value updated ∧ lt (pair body updated) queryBound ∧
      Key.Graph (num 0) updated body bodyKey ∧
      Key.Graph (num 0) aliasEnv tail bodyKey := by
  rcases law with ⟨j,y,a,rfl,wf,safe,sub⟩ | ⟨j,a,rfl,rfl,wf⟩
  · have binders := Patch.sameBinder first second
    subst j
    obtain ⟨value,lookup⟩ := Diagonal.existsLookup aliasEnv y
    obtain ⟨updated,next⟩ := Choice.nextExists sourceEnv i value
    obtain ⟨other,otherNext⟩ := Choice.nextExists aliasEnv i value
    have limits := box i body a sourceEnv aliasEnv sourceSmall aliasSmall
      value (Tower.available i a aliasEnv y value lookup) updated other next otherNext
    obtain ⟨bodyKey,bodyGraph,targetGraph⟩ :=
      Patch.instantiateAlias formed wf first second safe sub lookup next
    exact ⟨value,updated,bodyKey,admitted y value lookup,limits.1,
      next,limits.2.1,bodyGraph,targetGraph⟩
  · have binders := Patch.sameBinder first second
    subst j
    obtain ⟨value,lookup⟩ := Diagonal.existsLookup aliasEnv i
    obtain ⟨updated,next⟩ := Choice.nextExists sourceEnv i value
    obtain ⟨other,otherNext⟩ := Choice.nextExists aliasEnv i value
    have limits := box i body tail sourceEnv aliasEnv sourceSmall aliasSmall
      value (Tower.available i tail aliasEnv i value lookup) updated other next otherNext
    have own : Assignment.Change aliasEnv i value aliasEnv :=
      ⟨lookup,fun _ _ _ hit => hit⟩
    obtain ⟨scope,protectedKey,header,adds,bodyGraph⟩ := first.all
    have shaped : Key.Graph (num 0) aliasEnv (atom 4 i tail)
        (atom 4 (Key.boundKey i) protectedKey) := header ▸ second
    obtain ⟨otherBody,otherScope,shape,otherAdds,otherGraph⟩ := shaped.outputAll
    have bodies : tail = otherBody := (pair_inj (pair_inj (pair_inj shape).2).2).1
    subst otherBody
    have moved := otherGraph.changeScope
      (fun index => (otherAdds index).trans (adds index).symm)
    obtain ⟨bodyKey,updatedGraph⟩ := Key.total updated body (num 0)
    obtain ⟨otherKey,aliasGraph⟩ := Key.total aliasEnv tail (num 0)
    have same := Key.release formed adds next.1 own bodyGraph moved updatedGraph aliasGraph
    exact ⟨value,updated,bodyKey,admitted i value lookup,limits.1,next,limits.2.1,
      updatedGraph,same.symm ▸ aliasGraph⟩

/-- Both direct clause shapes use their real lookup value and least
update. The actual candidate supplies the exact slice signs. A bad
target produces a concrete lower clause in that degree's own window. -/
theorem directDrop
    {p s plan top codeBound z challenge i body sourceEnv q head tail aliasEnv sourceKey
      patchBinder patchBody patchEnv patchDegree chosen
      planSeed n start bottom sourceCut queryBound : M}
    (candidate : Coded.Candidate h p s plan top codeBound z)
    (source : Mask h challenge p s)
    (marked : mark p (atom 4 i body) sourceEnv)
    (rank : Degree (atom 4 i body) q) (inside : le q top)
    (sourceTyped : Assignment.Admissible (names h) sourceEnv)
    (first : Key.Graph (num 0) sourceEnv (atom 4 i body) sourceKey)
    (law : FiniteResponses.Direct head tail)
    (admitted : Assignment.Admissible (names h) aliasEnv)
    (second : Key.Graph (num 0) aliasEnv head sourceKey)
    (chosenRoot : Key.Graph (num 0) patchEnv (atom 4 patchBinder patchBody) chosen)
    (chosenRank : Degree (atom 4 patchBinder patchBody) patchDegree)
    (chosenSmall : lt chosen codeBound)
    (safe : ResponsePrefixes.NoNegativeBelow h bottom s chosen)
    (built : Windows.Plan (Windows.Cover planSeed) n start plan)
    (topInside : le top n) (atBottom : Lookup plan (num 0) bottom)
    (box : Windows.Box sourceCut queryBound)
    (sourceSmall : lt (pair (atom 4 i body) sourceEnv) sourceCut)
    (aliasSmall : lt (pair head aliasEnv) sourceCut)
    (large : le (prefixWitnessLimit sourceCut) challenge)
    (queries : ∀ d, lt d q → ∀ window, Lookup plan d window → le queryBound window)
    (badTarget : ¬ Truncate.Read
      (WindowPatch.Terminal (Coded.Terminal z) h p plan top patchDegree chosen)
        tail aliasEnv) :
    ∃ value updated, names h value ∧ Next sourceEnv i value updated ∧
      lt (pair body updated) queryBound ∧
      ∃ failure : Failure
        (WindowPatch.Terminal (Coded.Terminal z) h p plan top patchDegree chosen)
          h updated q (S body),
        ∀ window, Lookup plan failure.degree window →
          lt (pair failure.code updated) window := by
  have formed : WF body := NormImages.wfAll (source.formed (.inl marked))
  obtain ⟨value,updated,bodyKey,domain,valueSmall,next,bodySmall,bodyGraph,targetGraph⟩ :=
    directQuery formed first law admitted second box sourceSmall aliasSmall
  have typed := Assignment.preserves sourceTyped domain next.1
  have excluded : ¬ Windows.Source h s plan top chosen :=
    safe.noWindowSource built topInside atBottom chosenRoot chosenRank
  obtain ⟨u,left⟩ := RankSlice.clip p q
  obtain ⟨v,right⟩ := RankSlice.clip s q
  have universal := Truncate.universalKey chosenRoot
  have signs := candidate.windowSliceSigns universal chosenSmall excluded
    source left right inside typed
    (fun d lower window read => lt_of_lt_of_le bodySmall (queries d lower window read))
      (r := patchDegree)
  have predicate := WindowPatch.terminalDefined
    (Coded.terminalDefined z) h p plan top patchDegree chosen
  have atomic := WindowPatch.equality (Coded.terminalDefined z)
    universal (Coded.atomicAt z updated) (h := h) (p := p) (plan := plan)
      (top := top) (r := patchDegree)
  have falseBody : ¬ Truncate.Read
      (WindowPatch.Terminal (Coded.Terminal z) h p plan top patchDegree chosen)
        body updated := fun yes =>
    badTarget ((Truncate.readAt targetGraph).mpr ((Truncate.readAt bodyGraph).mp yes))
  obtain ⟨failure⟩ := positiveFailure source marked rank
    (.inl (lt_of_lt_of_le valueSmall large)) domain next typed
    left right predicate atomic signs falseBody
  refine ⟨value,updated,domain,next,bodySmall,failure,?_⟩
  intro window read
  exact MultiArchiveMax.pointSmall (lt_succ.mp failure.small)
    (lt_of_lt_of_le bodySmall (queries failure.degree failure.lower window read))

#print axioms extract
#print axioms positiveFailure
#print axioms directDrop
end LTF.RULES.RankTail.ResponseDrop
