import LTF.RULES.RankTailProjectedDemands

/-! Every admitted universal in the original finite node window that
responds relative to the same actual prefix is recorded by arithmetic
comprehension. The internal least false degree is selected from all
these nodes, including those not reached by active distribution edges. -/
namespace LTF.RULES.RankTail.VisibleResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open ResponsePrefixes (Family Responds)
open ResponseSaturation (Good LeastFalse)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS nodes k t code i a e q : M}

def Records (h r seedP seedS nodes k t code : M) :=
  ∀ point, bit code point ↔
    lt point nodes ∧ Good h r seedP seedS k t point

theorem complete (h r seedP seedS nodes k t : M) :
    ∃ code, Records h r seedP seedS nodes k t code := by
  have defined : Definable (fun point : M =>
      lt point nodes ∧ Good h r seedP seedS k t point) := by
    unfold Definable
    exact dp_and (dp_lt (dt_var 0) (dt_const nodes))
      (app₁ (ResponseSaturation.goodDefined h r seedP seedS k t) (dt_var 0))
  obtain ⟨code,records,_⟩ := Names.code_of defined nodes (fun _ yes => yes.1)
  exact ⟨code,records⟩

theorem Records.healthy
    (records : Records h r seedP seedS nodes k t code) :
    ∀ point, bit code point →
      lt point nodes ∧ Good h r seedP seedS k t point :=
  fun point hit => (records point).mp hit

theorem Records.closure
    (records : Records h r seedP seedS nodes k t code) (rows : M) :
    InternalHorn.Closed (ProjectedDemands.Edge h rows k t) code nodes code := by
  constructor
  · exact fun _ _ hit => hit
  · intro first second target small rule firstHit _
    have source := (records first).mp firstHit
    apply (records target).mpr
    refine ⟨small,?_⟩
    rcases rule with ordinary | projected
    · exact ResponseSaturation.stepGood ordinary source.2
    · exact ProjectedDemands.projectedGood projected source.2

theorem Records.member
    (records : Records h r seedP seedS nodes k t code)
    (small : lt (pair (atom 4 i a) e) nodes)
    (wf : WF a) (typed : Assignment.Admissible (names h) e)
    (response : Responds h r seedP seedS k t i a e) :
    mark code (atom 4 i a) e :=
  (records _).mpr ⟨small,i,a,e,rfl,wf,typed,response⟩

/-- All visible responding nodes are compared, not just derived ones. -/
theorem Records.minimum
    (records : Records h r seedP seedS nodes k t code)
    (selected : LeastFalse code t)
    (small : lt (pair (atom 4 i a) e) nodes)
    (wf : WF a) (typed : Assignment.Admissible (names h) e)
    (response : Responds h r seedP seedS k t i a e)
    (denied : ¬ mark t (atom 4 i a) e)
    (rank : Degree (atom 4 i a) q) : le selected.degree q :=
  le_of_not_lt (selected.least i a e q
    (records.member small wf typed response) denied rank)

/-- The real parent remains explicitly recorded, so the selected
degree is bounded by its actual degree, hence by the response rank. -/
theorem select
    (marked : mark seedP (atom 4 i a) e)
    (wf : WF a) (typed : Assignment.Admissible (names h) e)
    (rank : Degree (atom 4 i a) q) (within : le q r)
    (small : lt (pair (atom 4 i a) e) nodes)
    (denied : ¬ mark t (atom 4 i a) e) :
    ∃ code, Records h r seedP seedS nodes k t code ∧
      mark code (atom 4 i a) e ∧
      ∃ selected : LeastFalse code t, le selected.degree q := by
  obtain ⟨code,records⟩ := complete h r seedP seedS nodes k t
  have member := records.member small wf typed
    (ResponsePrefixes.parentRespondsBelow marked rank within typed)
  obtain ⟨selected⟩ := ResponseSaturation.leastFalse ⟨i,a,e,member,denied,rank⟩
  exact ⟨code,records,member,selected,
    le_of_not_lt (selected.least i a e q member denied rank)⟩

/-- Even an alias outside the node window has every actual raw tail
true inside the larger condition prefix. A singleton catalogue is
constructed here, so no catalogue-completeness assumption is needed. -/
theorem Records.clause
    (records : Records h r seedP seedS nodes k t code)
    (selected : LeastFalse code t)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (room : le nodes k)
    {head tail env : M}
    (law : FiniteCut.Clause head tail)
    (typed : Assignment.Admissible (names h) env)
    (small : lt (pair tail env) k)
    (graph : Key.Graph (num 0) env head selected.key) :
    mark t tail env := by
  obtain ⟨rows,single⟩ := Diagonal.singleton head (pair tail env)
  have row : FiniteCut.At rows head tail env :=
    (single head (pair tail env)).mpr ⟨rfl,rfl⟩
  exact ProjectedDemands.clause selected stable room
    (records.closure rows) records.healthy law row typed small graph

theorem Records.demands
    (records : Records h r seedP seedS nodes k t code)
    (selected : LeastFalse code t)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (room : le nodes k)
    {rows kept goals : M}
    (valid : FiniteCut.Valid rows)
    (points : ∀ head tail env, FiniteCut.At rows head tail env →
      Assignment.Admissible (names h) env ∧ lt (pair tail env) k)
    (splitting : FiniteCut.Split selected.key rows kept goals) :
    ∀ tail env, mark goals tail env → mark t tail env := by
  intro tail env hit
  obtain ⟨head,row,graph⟩ := (splitting.2 tail env).mp hit
  have bounds := points head tail env row
  exact records.clause selected stable room (valid head tail env row)
    bounds.1 bounds.2 graph

#print axioms complete
#print axioms select
#print axioms Records.clause
#print axioms Records.minimum
end LTF.RULES.RankTail.VisibleResponses
