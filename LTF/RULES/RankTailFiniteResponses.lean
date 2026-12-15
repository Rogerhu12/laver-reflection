import LTF.RULES.RankTailFiniteCut
import LTF.RULES.RankTailWindowJoint

/-! Actual positive parent responses discharge a finite batch of
raw instantiation and self consequents in one lower-rank joint table.
The query bound and challenge precede the response mask. Distribution
consequents remain the separate conditional-cut obligation. -/
namespace LTF.RULES.RankTail.FiniteResponses
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r b p s u v cut bound t i body sourceEnv chosen head tail env : M}

/-- The two raw clause shapes whose consequents are actual values
of their universal bodies at one named update. -/
def Direct (head tail : M) :=
  (∃ x y a, head = atom 4 x a ∧ WF a ∧ Safe x y a ∧ Subst x y a tail) ∨
    (∃ x a, head = atom 4 x a ∧ tail = a ∧ WF a)

theorem Direct.clause (law : Direct head tail) : FiniteCut.Clause head tail := by
  rcases law with inst | own
  · exact .inl inst
  · exact .inr (.inr own)

private theorem recordBounds
    (small : lt (pair head (pair tail env)) cut) :
    lt (pair head env) (pair cut cut) ∧ lt (pair tail env) cut := by
  have first : lt head cut := lt_trans (fst_lt_pair head (pair tail env)) small
  have rest : lt (pair tail env) cut :=
    lt_trans (snd_lt_pair head (pair tail env)) small
  have last : lt env cut := lt_trans (snd_lt_pair tail env) rest
  exact ⟨pair_lt_pair first last,rest⟩

/-- Both the updated body point and the original consequent point
fit the same table cutoff. -/
theorem responseBox (cut : M) :
    ∃ bound, le cut bound ∧ Windows.Box (pair cut cut) bound := by
  obtain ⟨raw,box⟩ := queryBox (pair cut cut)
  exact ⟨add cut raw,le_add_right cut raw,
    Windows.Box.grow box (le_add_left cut raw)⟩

/-- Consume the actual row at its actual least update, using the
given joint table and the same two exact strict slices. -/
theorem parentResponse {value updated : M}
    (source : Mask h b p s)
    (marked : mark p (atom 4 i body) sourceEnv)
    (rank : Degree (atom 4 i body) r)
    (admitted : Assignment.Admissible (names h) sourceEnv)
    (domain : names h value)
    (allowed : lt value b ∨ Choice.chart selector i body sourceEnv value)
    (next : Next sourceEnv i value updated)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (table : GlobalFiniteTable h u v bound t)
    (small : lt (pair body updated) bound) : mark t body updated := by
  obtain ⟨actual,actualNext,forced⟩ :=
    ((source (atom 4 i body) sourceEnv (.inl marked)).2.2.2
      i body r rfl rank).1 marked value allowed domain
  have same : actual = updated := Choice.nextUnique actualNext next
  subst actual
  exact (table.forces (Assignment.preserves admitted domain next.1)
    small (forced.onSlice left right)).mpr trivial

theorem instanceTail {x y a d : M}
    (box : Windows.Box (pair cut cut) bound) (room : le cut bound)
    (large : le (prefixWitnessLimit (pair cut cut)) b)
    (source : Mask h b p s)
    (marked : mark p (atom 4 i body) sourceEnv)
    (rank : Degree (atom 4 i body) r)
    (admittedSource : Assignment.Admissible (names h) sourceEnv)
    (smallSource : lt (pair (atom 4 i body) sourceEnv) cut)
    (root : Key.Graph (num 0) sourceEnv (atom 4 i body) chosen)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (table : GlobalFiniteTable h u v bound t)
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (admitted : Assignment.Admissible (names h) env)
    (smallRow : lt (pair (atom 4 x a) (pair d env)) cut)
    (otherGraph : Key.Graph (num 0) env (atom 4 x a) chosen) :
    mark t d env := by
  have binders := Patch.sameBinder root otherGraph
  subst x
  have sourceBound : lt (pair (atom 4 i body) sourceEnv) (pair cut cut) :=
    lt_trans smallSource (fst_lt_pair cut cut)
  have points := recordBounds smallRow
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup env y
  have domain : names h value := admitted y value lookup
  obtain ⟨updated,next⟩ := Choice.nextExists sourceEnv i value
  obtain ⟨other,otherNext⟩ := Choice.nextExists env i value
  have limits := box i body a sourceEnv env sourceBound points.1
    value (Tower.available i a env y value lookup) updated other next otherNext
  have formed : WF body := NormImages.wfAll (source.formed (.inl marked))
  obtain ⟨key,bodyGraph,targetGraph⟩ :=
    Patch.instantiateAlias formed wf root otherGraph safe sub lookup next
  have yes := parentResponse source marked rank admittedSource domain
    (.inl (lt_of_lt_of_le limits.1 large)) next left right table limits.2.1
  have same := table.2 body updated d env key limits.2.1
    (lt_of_lt_of_le points.2 room) formed (RawTree.substWF wf sub)
    (Assignment.preserves admittedSource domain next.1) admitted bodyGraph targetGraph
  exact same.mp yes

private theorem selfKey {x a value updated : M}
    (formed : WF body)
    (root : Key.Graph (num 0) sourceEnv (atom 4 i body) chosen)
    (otherGraph : Key.Graph (num 0) env (atom 4 x a) chosen)
    (lookup : Lookup env x value) (next : Next sourceEnv i value updated) :
    ∃ key, Key.Graph (num 0) updated body key ∧ Key.Graph (num 0) env a key := by
  have binders := Patch.sameBinder root otherGraph
  subst x
  obtain ⟨scope,protectedKey,rfl,adds,bodyGraph⟩ := root.all
  obtain ⟨otherBody,otherScope,equal,otherAdds,aliasBodyGraph⟩ := otherGraph.outputAll
  have bodies : a = otherBody := (pair_inj (pair_inj (pair_inj equal).2).2).1
  subst otherBody
  have moved := aliasBodyGraph.changeScope
    (fun index => (otherAdds index).trans (adds index).symm)
  have own : Assignment.Change env i value env :=
    ⟨lookup,fun _ _ _ read => read⟩
  obtain ⟨key,first⟩ := Key.total updated body (num 0)
  obtain ⟨other,second⟩ := Key.total env a (num 0)
  have same := Key.release formed adds next.1 own bodyGraph moved first second
  exact ⟨key,first,same.symm ▸ second⟩

theorem selfTail {x a : M}
    (box : Windows.Box (pair cut cut) bound) (room : le cut bound)
    (large : le (prefixWitnessLimit (pair cut cut)) b)
    (source : Mask h b p s)
    (marked : mark p (atom 4 i body) sourceEnv)
    (rank : Degree (atom 4 i body) r)
    (admittedSource : Assignment.Admissible (names h) sourceEnv)
    (smallSource : lt (pair (atom 4 i body) sourceEnv) cut)
    (root : Key.Graph (num 0) sourceEnv (atom 4 i body) chosen)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (table : GlobalFiniteTable h u v bound t)
    (wf : WF a) (admitted : Assignment.Admissible (names h) env)
    (smallRow : lt (pair (atom 4 x a) (pair a env)) cut)
    (otherGraph : Key.Graph (num 0) env (atom 4 x a) chosen) :
    mark t a env := by
  have binders := Patch.sameBinder root otherGraph
  subst x
  have sourceBound : lt (pair (atom 4 i body) sourceEnv) (pair cut cut) :=
    lt_trans smallSource (fst_lt_pair cut cut)
  have points := recordBounds smallRow
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup env i
  have domain : names h value := admitted i value lookup
  obtain ⟨updated,next⟩ := Choice.nextExists sourceEnv i value
  obtain ⟨other,otherNext⟩ := Choice.nextExists env i value
  have limits := box i body a sourceEnv env sourceBound points.1
    value (Tower.available i a env i value lookup) updated other next otherNext
  have formed : WF body := NormImages.wfAll (source.formed (.inl marked))
  obtain ⟨key,bodyGraph,targetGraph⟩ := selfKey formed root otherGraph lookup next
  have yes := parentResponse source marked rank admittedSource domain
    (.inl (lt_of_lt_of_le limits.1 large)) next left right table limits.2.1
  have same := table.2 body updated a env key limits.2.1
    (lt_of_lt_of_le points.2 room) formed wf
    (Assignment.preserves admittedSource domain next.1) admitted bodyGraph targetGraph
  exact same.mp yes

/-- Every selected inst/self row is read in the same table; the
source response and its lower support are not reselected per tail. -/
theorem directTail
    (box : Windows.Box (pair cut cut) bound) (room : le cut bound)
    (large : le (prefixWitnessLimit (pair cut cut)) b)
    (source : Mask h b p s)
    (marked : mark p (atom 4 i body) sourceEnv)
    (rank : Degree (atom 4 i body) r)
    (admittedSource : Assignment.Admissible (names h) sourceEnv)
    (smallSource : lt (pair (atom 4 i body) sourceEnv) cut)
    (root : Key.Graph (num 0) sourceEnv (atom 4 i body) chosen)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (table : GlobalFiniteTable h u v bound t)
    (law : Direct head tail)
    (admitted : Assignment.Admissible (names h) env)
    (smallRow : lt (pair head (pair tail env)) cut)
    (otherGraph : Key.Graph (num 0) env head chosen) : mark t tail env := by
  rcases law with ⟨x,y,a,rfl,wf,safe,sub⟩ | ⟨x,a,rfl,rfl,wf⟩
  · exact instanceTail box room large source marked rank admittedSource smallSource root
      left right table wf safe sub admitted smallRow otherGraph
  · exact selfTail box room large source marked rank admittedSource smallSource root
      left right table wf admitted smallRow otherGraph

/-- One bound and challenge work for every later response mask,
every strict degree, and all its same-key inst/self rows. The only
completion input is the actual strict lower Joint hypothesis. -/
theorem prepare {top : M}
    (lowerJoint : ∀ q, lt q top → Joint h q) (cut requested : M) :
    ∃ bound b, le cut bound ∧ le requested b ∧
      ∀ r, lt r top → ∀ p s u v, Mask h b p s →
        RankSlice.Slice p r u → RankSlice.Slice s r v →
        ∃ t, GlobalFiniteTable h u v bound t ∧
          ∀ i body sourceEnv chosen,
            mark p (atom 4 i body) sourceEnv →
            Degree (atom 4 i body) r →
            Assignment.Admissible (names h) sourceEnv →
            lt (pair (atom 4 i body) sourceEnv) cut →
            Key.Graph (num 0) sourceEnv (atom 4 i body) chosen →
            ∀ head tail env, Direct head tail →
              Assignment.Admissible (names h) env →
              lt (pair head (pair tail env)) cut →
              Key.Graph (num 0) env head chosen → mark t tail env := by
  obtain ⟨bound,room,box⟩ := responseBox cut
  obtain ⟨b,enough,ready⟩ := Windows.uniformBound lowerJoint bound
    (add requested (prefixWitnessLimit (pair cut cut)))
  have large : le (prefixWitnessLimit (pair cut cut)) b :=
    le_trans (le_add_left requested (prefixWitnessLimit (pair cut cut))) enough
  refine ⟨bound,b,room,
    le_trans (le_add_right requested (prefixWitnessLimit (pair cut cut))) enough,?_⟩
  intro r smaller p s u v source left right
  obtain ⟨t,table⟩ := ready r smaller u v
    (source.clip left right) (RankPersistent.closed left right)
  refine ⟨t,table,?_⟩
  intro i body sourceEnv chosen marked rank admittedSource smallSource root
    head tail env law admitted smallRow otherGraph
  exact directTail box room large source marked rank admittedSource smallSource root
    left right table law admitted smallRow otherGraph

#print axioms parentResponse
#print axioms instanceTail
#print axioms selfTail
#print axioms directTail
#print axioms prepare
end LTF.RULES.RankTail.FiniteResponses
