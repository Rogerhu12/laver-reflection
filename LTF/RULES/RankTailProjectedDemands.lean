import LTF.RULES.RankTailDemandChoice

/-! A larger condition prefix may use distribution aliases outside
the finite node bound. Each projected edge returns to the original
source's proper right child. -/
namespace LTF.RULES.RankTail.ProjectedDemands
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
open ResponsePrefixes (Family Responds)
open ResponseSaturation (Good Start LeastFalse)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS rows nodes k t starts closed point : M}

def Projected (h rows k t premises target : M) :=
  ∃ i left right e a b f key targetKey,
    premises = pair (pair (atom 4 i (atom 3 left right)) e)
      (pair (atom 4 i (atom 3 left right)) e) ∧
    target = pair (atom 4 i right) e ∧
    WF left ∧ WF right ∧ WF a ∧ WF b ∧ Absent i a ∧
    Assignment.Admissible (names h) e ∧ Assignment.Admissible (names h) f ∧
    Key.Graph (num 0) e (atom 4 i (atom 3 left right)) key ∧
    Key.Graph (num 0) f (atom 4 i (atom 3 a b)) key ∧
    Key.Graph (num 0) e (atom 4 i right) targetKey ∧
    Key.Graph (num 0) f (atom 4 i b) targetKey ∧
    FiniteCut.At rows (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) f ∧
    lt (pair a f) k ∧ mark t a f

def Edge (h rows k t premises target : M) :=
  ResponseSaturation.Step h rows k t premises target ∨
    Projected h rows k t premises target

theorem projectedDefined (h rows k t : M) : Definable₂ (Projected h rows k t) := by
  unfold Definable₂ Projected Absent FiniteCut.At atom
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₄ Key.defGraph
    | apply app₂ (RawRec.runDef (M := M) B.Raw.free)
    | apply dp_bit
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_ex

theorem edgeDefined (h rows k t : M) : Definable₂ (Edge h rows k t) := by
  unfold Definable₂ Edge
  exact dp_or (app₂ (ResponseSaturation.stepDefined h rows k t) (dt_var 0) (dt_var 1))
    (app₂ (projectedDefined h rows k t) (dt_var 0) (dt_var 1))

theorem projectedGood {first second target : M}
    (rule : Projected h rows k t (pair first second) target)
    (good : Good h r seedP seedS k t first) :
    Good h r seedP seedS k t target := by
  obtain ⟨i,left,right,e,a,b,f,key,targetKey,premises,result,
    wl,wr,wa,wb,absent,typed,admitted,original,alias,rootTarget,aliasTarget,_,small,condition⟩ := rule
  have source : Good h r seedP seedS k t (pair (atom 4 i (atom 3 left right)) e) :=
    (pair_inj premises).1 ▸ good
  have originalResponse := (ResponseSaturation.Good.unpack source).2.2
  have displayed := ResponsePrefixes.Responds.alias originalResponse
    (RawTree.wfImpIntro wl wr) (RawTree.wfImpIntro wa wb) typed admitted original alias
  have dropped := ResponsePrefixes.Responds.drop displayed wa absent admitted small condition
  exact result.symm ▸ ⟨i,right,e,rfl,wr,typed,
    ResponsePrefixes.Responds.alias dropped wb wr admitted typed aliasTarget rootTarget⟩

theorem complete (h r seedP seedS rows nodes k t : M) :
    ∃ starts closed,
      (∀ point, bit starts point ↔ Start h r seedP point) ∧
      (∀ point, bit closed point ↔
        InternalHorn.Derived (Edge h rows k t) starts nodes point) ∧
      InternalHorn.Closed (Edge h rows k t) starts nodes closed ∧
      (∀ point, bit closed point →
        lt point nodes ∧ Good h r seedP seedS k t point) := by
  obtain ⟨starts,initial⟩ := ResponseSaturation.startCode h r seedP
  obtain ⟨closed,spec,closure⟩ := InternalHorn.least (edgeDefined h rows k t) starts nodes
  refine ⟨starts,closed,initial,spec,closure,?_⟩
  intro point hit
  have derived := (spec point).mp hit
  refine ⟨derived.1,?_⟩
  apply InternalHorn.invariant (ResponseSaturation.goodDefined h r seedP seedS k t)
    (fun point _ hit => ResponseSaturation.startGood ((initial point).mp hit)) ?_ derived
  intro a b c _ rule first _
  rcases rule with old | projected
  · exact ResponseSaturation.stepGood old first
  · exact projectedGood projected first

theorem distribution
    (selected : LeastFalse closed t)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (room : le nodes k)
    (closure : InternalHorn.Closed (Edge h rows k t) starts nodes closed)
    (healthy : ∀ point, bit closed point →
      lt point nodes ∧ Good h r seedP seedS k t point)
    {j a b env : M}
    (wa : WF a) (wb : WF b) (absent : Absent j a)
    (typed : Assignment.Admissible (names h) env)
    (row : FiniteCut.At rows (atom 4 j (atom 3 a b)) (atom 3 a (atom 4 j b)) env)
    (small : lt (pair (atom 3 a (atom 4 j b)) env) k)
    (graph : Key.Graph (num 0) env (atom 4 j (atom 3 a b)) selected.key) :
    mark t (atom 3 a (atom 4 j b)) env := by
  have binders := Patch.sameBinder selected.graph graph
  subst j
  apply (ResponsePrefixes.prefixImplication stable typed small).mpr
  intro condition
  apply Classical.byContradiction
  intro denied
  have source := healthy _ selected.member
  have good := ResponseSaturation.Good.unpack source.2
  obtain ⟨left,right,targetKey,shape,rootTarget,aliasTarget⟩ :=
    Conditional.rightHead selected.graph graph
  have children : WF left ∧ WF right :=
    DistFresh.wfImpChildren (shape ▸ good.1)
  have rightBelow : lt right selected.body := by
    rw [shape]
    exact Choice.rightSmall 3 left right
  have targetSmall : lt (pair (atom 4 selected.binder right) selected.env) nodes :=
    MultiArchiveMax.pointSmall (.inl (Conditional.headSmall selected.binder rightBelow)) source.1
  have conditionSmall := MultiArchiveMax.pointSmall
    (.inl (Choice.leftSmall 3 a (atom 4 selected.binder b))) small
  have aliasSmall := MultiArchiveMax.pointSmall
    (.inl (Choice.rightSmall 3 a (atom 4 selected.binder b))) small
  have original : Key.Graph (num 0) selected.env
      (atom 4 selected.binder (atom 3 left right)) selected.key := shape ▸ selected.graph
  have target : mark closed (atom 4 selected.binder right) selected.env :=
    closure.2 _ _ _ targetSmall
      (.inr ⟨selected.binder,left,right,selected.env,a,b,env,selected.key,targetKey,
        by rw [shape],rfl,children.1,children.2,wa,wb,absent,good.2.1,typed,
        original,graph,rootTarget,aliasTarget,row,conditionSmall,condition⟩)
      selected.member selected.member
  have noRoot : ¬ mark t (atom 4 selected.binder right) selected.env := by
    intro yes
    exact denied ((ResponsePrefixes.prefixCoherent stable
      (RawTree.wfAllIntro selected.binder children.2)
      (RawTree.wfAllIntro selected.binder wb)
      good.2.1 typed (lt_of_lt_of_le targetSmall room) aliasSmall rootTarget aliasTarget).mp yes)
  obtain ⟨q,degree⟩ := KeyDegree.total (atom 4 selected.binder right)
  have parentRank : Degree (atom 4 selected.binder (atom 3 left right)) selected.degree :=
    shape ▸ selected.rank
  exact selected.least selected.binder right selected.env q target noRoot degree
    (DistRank.targetBelow parentRank degree)

theorem clause
    (selected : LeastFalse closed t)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (room : le nodes k)
    (closure : InternalHorn.Closed (Edge h rows k t) starts nodes closed)
    (healthy : ∀ point, bit closed point →
      lt point nodes ∧ Good h r seedP seedS k t point)
    {head tail env : M}
    (law : FiniteCut.Clause head tail) (row : FiniteCut.At rows head tail env)
    (typed : Assignment.Admissible (names h) env)
    (small : lt (pair tail env) k)
    (graph : Key.Graph (num 0) env head selected.key) :
    mark t tail env := by
  rcases law with ⟨j,y,b,headEqual,wf,safe,sub⟩ |
    ⟨j,a,b,headEqual,tailEqual,wa,wb,absent⟩ |
    ⟨j,b,headEqual,tailEqual,wf⟩
  · subst head
    exact ResponseSaturation.directDemand stable (healthy _ selected.member).2
      (.inl ⟨j,y,b,rfl,wf,safe,sub⟩) typed selected.graph graph small
  · subst head tail
    exact distribution selected stable room closure healthy wa wb absent typed row small graph
  · subst head tail
    exact ResponseSaturation.directDemand stable (healthy _ selected.member).2
      (.inr ⟨j,b,rfl,rfl,wf⟩) typed selected.graph graph small

theorem demands
    (selected : LeastFalse closed t)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (room : le nodes k)
    (closure : InternalHorn.Closed (Edge h rows k t) starts nodes closed)
    (healthy : ∀ point, bit closed point →
      lt point nodes ∧ Good h r seedP seedS k t point)
    (valid : FiniteCut.Valid rows)
    (points : ∀ head tail env, FiniteCut.At rows head tail env →
      Assignment.Admissible (names h) env ∧ lt (pair tail env) k)
    {kept goals : M} (splitting : FiniteCut.Split selected.key rows kept goals) :
    ∀ tail env, mark goals tail env → mark t tail env := by
  intro tail env hit
  obtain ⟨head,row,graph⟩ := (splitting.2 tail env).mp hit
  have bounds := points head tail env row
  exact clause selected stable room closure healthy (valid head tail env row)
    row bounds.1 bounds.2 graph

theorem select
    {i a e q : M}
    (marked : mark seedP (atom 4 i a) e)
    (wf : WF a) (typed : Assignment.Admissible (names h) e)
    (rank : Degree (atom 4 i a) q) (within : le q r)
    (small : lt (pair (atom 4 i a) e) nodes)
    (denied : ¬ mark t (atom 4 i a) e) :
    ∃ starts closed,
      InternalHorn.Closed (Edge h rows k t) starts nodes closed ∧
      (∀ point, bit closed point →
        lt point nodes ∧ Good h r seedP seedS k t point) ∧
      Nonempty (LeastFalse closed t) := by
  obtain ⟨starts,closed,initial,_,closure,healthy⟩ :=
    complete h r seedP seedS rows nodes k t
  have start : bit starts (pair (atom 4 i a) e) :=
    (initial _).mpr ⟨i,a,e,q,rfl,wf,typed,marked,rank,within⟩
  have member : mark closed (atom 4 i a) e := closure.1 _ small start
  exact ⟨starts,closed,closure,healthy,
    ResponseSaturation.leastFalse ⟨i,a,e,member,denied,rank⟩⟩

#print axioms projectedDefined
#print axioms complete
#print axioms distribution
#print axioms demands
#print axioms select
end LTF.RULES.RankTail.ProjectedDemands
