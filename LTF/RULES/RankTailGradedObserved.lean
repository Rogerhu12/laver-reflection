import LTF.RULES.RankTailGradedRaise
import LTF.RULES.RankTailWindowCut
import LTF.RULES.RankTailResponseWindows
import LTF.RULES.RankTailActualHead

/-! Actual observed representatives and their own-rank query windows.
A false head is never converted into a body counterexample here. -/
namespace LTF.RULES.RankTail.GradedProfile
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names selector)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h r p s plan top bottom bound z q key i body env : M}
variable {seed n start own table value updated : M}
variable {P : M → Prop}

structure UniversalObservation (h plan top i q key : M) where
  grade : M
  window : M
  body : M
  env : M
  lower : lt q grade
  inside : lt grade top
  lookup : Lookup plan grade window
  formed : WF body
  typed : Assignment.Admissible (names h) env
  point : lt (pair (atom 4 i body) env) window
  graph : Key.Graph (num 0) env (atom 4 i body) key
  rank : Degree (atom 4 i body) q

theorem Observed.universalObservation
    (seen : Observed h plan top key)
    (formed : WF body) (rank : Degree (atom 4 i body) q)
    (origin : Key.Graph (num 0) env (atom 4 i body) key) :
    Nonempty (UniversalObservation h plan top i q key) := by
  obtain ⟨grade,window,c,f,lower,inside,lookup,wf,_,typed,point,graph⟩ :=
    seen.above (RawTree.wfAllIntro i formed) rank origin
  obtain ⟨_,inner,equal,_,_⟩ := origin.all
  have alias : Key.Graph (num 0) f c (atom 4 (Key.boundKey i) inner) := by
    rw [← equal]
    exact graph
  obtain ⟨a,_,shape,_,_⟩ := alias.outputAll
  subst c
  obtain ⟨degree,atDegree⟩ := KeyDegree.total (atom 4 i a)
  have same := Key.measureCoincide (RawTree.wfAllIntro i formed)
    origin graph rank atDegree
  exact ⟨{
    grade := grade, window := window, body := a, env := f,
    lower := lower, inside := inside, lookup := lookup,
    formed := NormImages.wfAll wf, typed := typed, point := point,
    graph := graph, rank := same.symm ▸ atDegree
  }⟩

theorem UniversalObservation.self
    (observed : UniversalObservation h plan top i q key)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atOwn : Lookup plan q own) :
    FiniteCut.AtWindow own (atom 4 i observed.body) observed.body observed.env := by
  have point := lt_of_lt_of_le observed.point
    (built.monotone (le_of_lt observed.lower)
      (le_trans (le_of_lt observed.inside) within) observed.lookup atOwn)
  exact ⟨.inr (.inr ⟨i,observed.body,rfl,rfl,observed.formed⟩),
    .inr ⟨i,rfl,point⟩⟩

theorem UniversalObservation.bodyQuery
    (observed : UniversalObservation h plan top i q key)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atOwn : Lookup plan q own)
    (selected : Choice.chart selector i observed.body observed.env value)
    (next : Next observed.env i value updated) :
    RankBoolean.Hull q observed.body ∧
      lt (pair observed.body updated) own := by
  obtain ⟨degree,rank⟩ := KeyDegree.total observed.body
  have member : RankBoolean.Hull q observed.body :=
    RankBoolean.base ⟨observed.formed,degree,rank,
      KeyDegree.forallBody observed.formed observed.rank rank⟩
  have expanded : lt (pair (atom 4 i observed.body) observed.env)
      (S (add seed observed.window)) :=
    lt_of_lt_of_le observed.point
      (le_trans (le_add_left seed observed.window) (le_of_lt (lt_succ_self _)))
  have cover := built.coverBelow observed.lower
    (le_trans (le_of_lt observed.inside) within) observed.lookup atOwn
  obtain ⟨_,query,_⟩ :=
    cover.2 i observed.body observed.body observed.env observed.env
      expanded expanded value selected updated updated next next
  exact ⟨member,query⟩

theorem UniversalObservation.headRead
    (observed : UniversalObservation h plan top i q key)
    (matching : FinitePrefixTests.GradedAgrees (Coded.Terminal z) h plan top table) :
    Coded.Terminal z key ↔ mark table (atom 4 i observed.body) observed.env :=
  (Coded.readLeaf ⟨i,observed.body,.inr (.inr rfl)⟩ observed.graph).symm.trans
    (matching observed.grade observed.window _ observed.env observed.inside
      observed.lookup
      (RankBoolean.base ⟨RawTree.wfAllIntro i observed.formed,q,
        observed.rank,observed.lower⟩)
      observed.typed observed.point)

/-- The literal value and least update only transport an existing
body truth value. No counterexample value is manufactured. -/
theorem UniversalObservation.bodyRead
    (observed : UniversalObservation h plan top i q key)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atOwn : Lookup plan q own)
    (matching : FinitePrefixTests.GradedAgrees P h plan top table)
    (domain : names h value)
    (selected : Choice.chart selector i observed.body observed.env value)
    (next : Next observed.env i value updated) :
    Truncate.Read P observed.body updated ↔ mark table observed.body updated := by
  obtain ⟨member,point⟩ := observed.bodyQuery built within atOwn selected next
  exact matching q own observed.body updated
    (lt_trans observed.lower observed.inside) atOwn member
    (Assignment.preserves observed.typed domain next.1) point

theorem Candidate.realizedStable
    (old : Candidate h r p s plan bottom bound z)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le (S r) n) (first : Lookup plan (num 0) bottom) :
    ∃ table, AtomicResponses.Family h r p s bottom table ∧
      ExtendibleTables.Extendible (AtomicResponses.Family h r p s) bottom table ∧
      FinitePrefixTests.GradedAgrees (Coded.Terminal z) h plan (S r) table := by
  obtain ⟨table,stable,matching⟩ := old.2
  obtain ⟨fresh,actual,history,continues⟩ :=
    ExtendibleTables.Extendible.extend (AtomicResponses.familyDefined h r p s)
      (AtomicResponses.familyClosed h r p s) stable bottom
  refine ⟨fresh,actual,continues,?_⟩
  intro q window c e inside lookup member typed point
  have small := lt_of_lt_of_le point
    (built.belowFirst (le_trans (le_of_lt inside) within) lookup first)
  exact (matching q window c e inside lookup member typed point).trans
    (history (pair c e) small)

/-- Stabilization is in the fixed family only. It is not claimed
for a subfamily conditioned on additional distant profile values. -/
theorem UniversalObservation.stableAtOwn {F : M → M → Prop}
    (observed : UniversalObservation h plan top i q key)
    (built : Windows.Plan (Windows.ResponseCover F seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (actual : F bottom table) (atOwn : Lookup plan q own) :
    ExtendibleTables.Extendible F own table := by
  have positive : lt (num 0) q :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 16))
      (universalDegreeLower observed.rank)
  exact built.nonzeroStable first actual positive
    (le_trans (le_of_lt (lt_trans observed.lower observed.inside)) within) atOwn

#print axioms UniversalObservation.stableAtOwn
#print axioms Observed.universalObservation
#print axioms UniversalObservation.self
#print axioms UniversalObservation.bodyQuery
#print axioms UniversalObservation.headRead
#print axioms UniversalObservation.bodyRead
#print axioms Candidate.realizedStable
end LTF.RULES.RankTail.GradedProfile
