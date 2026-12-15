import LTF.RULES.RankTailResponseSaturation

/-! Least false demands are chosen across all binders of one actual
finite closure. Every selected consequent is read in the same prefix. -/
namespace LTF.RULES.RankTail.ResponseSaturation
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
open ResponsePrefixes (Family)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS rows k t starts closed i a e q : M}

def Bad (closed t q : M) :=
  ∃ i a e, mark closed (atom 4 i a) e ∧
    ¬ mark t (atom 4 i a) e ∧ Degree (atom 4 i a) q

theorem badDefined (closed t : M) : Definable (Bad closed t) := by
  unfold Definable Bad atom
  repeat' first
    | apply app₂ KeyDegree.defined
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_not
    | apply dp_and
    | apply dp_ex

structure LeastFalse (closed t : M) where
  binder : M
  body : M
  env : M
  degree : M
  key : M
  member : mark closed (atom 4 binder body) env
  denied : ¬ mark t (atom 4 binder body) env
  rank : Degree (atom 4 binder body) degree
  graph : Key.Graph (num 0) env (atom 4 binder body) key
  least : ∀ i a e q, mark closed (atom 4 i a) e →
    ¬ mark t (atom 4 i a) e → Degree (atom 4 i a) q → ¬ lt q degree

theorem leastFalse (existsOne : Bad closed t q) : Nonempty (LeastFalse closed t) := by
  obtain ⟨degree,⟨i,a,e,hit,no,rank⟩,least⟩ :=
    Names.least (badDefined closed t) q existsOne
  obtain ⟨key,graph⟩ := Key.total e (atom 4 i a) (num 0)
  exact ⟨{
    binder := i, body := a, env := e, degree := degree, key := key
    member := hit, denied := no, rank := rank, graph := graph
    least := fun j b f q hit no rank lower => least q lower ⟨j,b,f,hit,no,rank⟩
  }⟩

theorem LeastFalse.alias
    (selected : LeastFalse closed t)
    (closure : InternalHorn.Closed (Step h rows k t) starts k closed)
    (healthy : ∀ point, bit closed point → Good h r seedP seedS k t point)
    {j b env : M}
    (wf : WF b) (typed : Assignment.Admissible (names h) env)
    (small : lt (pair (atom 4 j b) env) k)
    (graph : Key.Graph (num 0) env (atom 4 j b) selected.key) :
    mark closed (atom 4 j b) env := by
  have source := Good.unpack (healthy _ selected.member)
  exact closure.2 _ _ _ small
    (.inl ⟨selected.binder,selected.body,selected.env,j,b,env,selected.key,
      rfl,rfl,source.1,wf,source.2.1,typed,selected.graph,graph⟩)
    selected.member selected.member

theorem LeastFalse.distribution
    (selected : LeastFalse closed t)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (closure : InternalHorn.Closed (Step h rows k t) starts k closed)
    (healthy : ∀ point, bit closed point → Good h r seedP seedS k t point)
    {j b c env : M}
    (wb : WF b) (wc : WF c) (absent : Absent j b)
    (typed : Assignment.Admissible (names h) env)
    (row : FiniteCut.At rows (atom 4 j (atom 3 b c)) (atom 3 b (atom 4 j c)) env)
    (headSmall : lt (pair (atom 4 j (atom 3 b c)) env) k)
    (tailSmall : lt (pair (atom 3 b (atom 4 j c)) env) k)
    (graph : Key.Graph (num 0) env (atom 4 j (atom 3 b c)) selected.key) :
    mark t (atom 3 b (atom 4 j c)) env := by
  apply (ResponsePrefixes.prefixImplication stable typed tailSmall).mpr
  intro condition
  apply Classical.byContradiction
  intro denied
  have parent := selected.alias closure healthy (RawTree.wfImpIntro wb wc)
    typed headSmall graph
  have conditionSmall := MultiArchiveMax.pointSmall
    (.inl (Choice.leftSmall 3 b (atom 4 j c))) tailSmall
  have targetSmall := MultiArchiveMax.pointSmall
    (.inl (Choice.rightSmall 3 b (atom 4 j c))) tailSmall
  have target : mark closed (atom 4 j c) env :=
    closure.2 _ _ _ targetSmall
      (.inr ⟨j,b,c,env,rfl,rfl,wb,wc,absent,typed,row,conditionSmall,condition⟩)
      parent parent
  obtain ⟨majorDegree,majorRank⟩ := KeyDegree.total (atom 4 j (atom 3 b c))
  obtain ⟨targetDegree,targetRank⟩ := KeyDegree.total (atom 4 j c)
  have source := Good.unpack (healthy _ selected.member)
  have same := Key.measureCoincide
    (RawTree.wfAllIntro selected.binder source.1)
    selected.graph graph selected.rank majorRank
  have lower := DistRank.targetBelow majorRank targetRank
  rw [← same] at lower
  exact selected.least j c env targetDegree target denied targetRank lower

theorem LeastFalse.clause
    (selected : LeastFalse closed t)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (closure : InternalHorn.Closed (Step h rows k t) starts k closed)
    (healthy : ∀ point, bit closed point → Good h r seedP seedS k t point)
    {head tail env : M}
    (law : FiniteCut.Clause head tail)
    (row : FiniteCut.At rows head tail env)
    (typed : Assignment.Admissible (names h) env)
    (headSmall : lt (pair head env) k) (tailSmall : lt (pair tail env) k)
    (graph : Key.Graph (num 0) env head selected.key) :
    mark t tail env := by
  rcases law with ⟨j,y,b,headEqual,wf,safe,sub⟩ |
    ⟨j,b,c,headEqual,tailEqual,wb,wc,absent⟩ |
    ⟨j,b,headEqual,tailEqual,wf⟩
  · subst head
    exact directDemand stable (healthy _ selected.member)
      (.inl ⟨j,y,b,rfl,wf,safe,sub⟩) typed selected.graph graph tailSmall
  · subst head tail
    exact selected.distribution stable closure healthy wb wc absent typed
      row headSmall tailSmall graph
  · subst head tail
    exact directDemand stable (healthy _ selected.member)
      (.inr ⟨j,b,rfl,rfl,wf⟩) typed selected.graph graph tailSmall

theorem LeastFalse.demands
    (selected : LeastFalse closed t)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (closure : InternalHorn.Closed (Step h rows k t) starts k closed)
    (healthy : ∀ point, bit closed point → Good h r seedP seedS k t point)
    (valid : FiniteCut.Valid rows)
    (points : ∀ head tail env, FiniteCut.At rows head tail env →
      Assignment.Admissible (names h) env ∧
      lt (pair head env) k ∧ lt (pair tail env) k)
    {kept goals : M}
    (splitting : FiniteCut.Split selected.key rows kept goals) :
    ∀ tail env, mark goals tail env → mark t tail env := by
  intro tail env hit
  obtain ⟨head,row,graph⟩ := (splitting.2 tail env).mp hit
  have bounds := points head tail env row
  exact selected.clause stable closure healthy (valid head tail env row)
    row bounds.1 bounds.2.1 bounds.2.2 graph

#print axioms leastFalse
#print axioms LeastFalse.distribution
#print axioms LeastFalse.clause
#print axioms LeastFalse.demands
end LTF.RULES.RankTail.ResponseSaturation
