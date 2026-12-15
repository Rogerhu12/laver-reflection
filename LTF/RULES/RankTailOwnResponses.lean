import LTF.RULES.Definable3
import LTF.RULES.RankTailVisibleResponses
import LTF.RULES.RankTailAuxiliaryExclusion
import LTF.RULES.RankTailAtomicResponses
import LTF.RULES.RankTailFiniteCatalogue

/-! Actual responses can answer the complete own-clause catalogue
at any requested finite box, while the selected universal point stays
inside the one original finite prefix. -/
namespace LTF.RULES.RankTail.OwnResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old point requested : M}

def OwnReady (h bound key table : M) :=
  ∀ head tail env, lt head bound → lt tail bound → lt env bound →
    FiniteCut.Clause head tail → Assignment.Admissible (names h) env →
    Key.Graph (num 0) env head key → mark table tail env

theorem ownReadyDefined (h : M) : Definable₃ (OwnReady h) := by
  unfold Definable₃ OwnReady
  repeat' first
    | apply app₂ FiniteCut.clauseDefined
    | apply SelfInner.admittedDef
    | apply app₄ Key.defGraph
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_imp
    | apply dp_all

theorem OwnReady.lower {bound smaller key table : M}
    (ready : OwnReady h bound key table) (below : le smaller bound) :
    OwnReady h smaller key table := by
  intro head tail env hh ht he law typed graph
  exact ready head tail env (lt_of_lt_of_le hh below)
    (lt_of_lt_of_le ht below) (lt_of_lt_of_le he below) law typed graph

def Stage (h r seedP seedS k old point requested : M) :=
  ∃ i body env degree key cut fresh p s u v,
    point = pair (atom 4 i body) env ∧ WF body ∧
    Assignment.Admissible (names h) env ∧
    Degree (atom 4 i body) degree ∧ le degree r ∧
    Key.Graph (num 0) env (atom 4 i body) key ∧
    ¬ mark old (atom 4 i body) env ∧
    le requested cut ∧ le k cut ∧ le (pair requested requested) cut ∧
    Mask h cut p s ∧ Free.Includes seedP seedS p s ∧
    RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
    GlobalFiniteTable h u v cut fresh ∧ AtomicResponses.AtomicTable h cut fresh ∧
    ExtendibleTables.Prefix k old fresh ∧
    OwnReady h requested key fresh ∧
    ResponsePrefixes.NoNegativeBelow h requested s key ∧
    ExtendibleTables.Extendible (AtomicResponses.Family h r seedP seedS) cut fresh

theorem stageDefined (h r seedP seedS k old : M) :
    Definable₂ (Stage h r seedP seedS k old) := by
  unfold Definable₂ Stage Free.Includes ResponsePrefixes.NoNegativeBelow atom le
  repeat' first
    | apply app₃ (ownReadyDefined h)
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₂ KeyDegree.defined
    | apply app₄ Key.defGraph
    | apply app₄ (tableDefined h)
    | apply app₂ (AtomicResponses.atomicDefined h)
    | apply app₂ (ExtendibleTables.prefixDefined k)
    | apply app₂ (ExtendibleTables.defined
        (AtomicResponses.familyDefined h r seedP seedS))
    | apply maskDef h
    | apply sliceDef
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem Stage.lower {larger : M}
    (source : Stage h r seedP seedS k old point larger) (below : le requested larger) :
    Stage h r seedP seedS k old point requested := by
  obtain ⟨i,body,env,degree,key,cut,fresh,p,s,u,v,equal,wf,typed,rank,inside,
    graph,denied,large,above,box,mask,keep,left,right,table,atoms,matching,
    ready,safe,continued⟩ := source
  have pairBelow : le (pair requested requested) (pair larger larger) := by
    rcases below with smaller | equal
    · exact .inl (pair_lt_pair smaller smaller)
    · rw [equal]
      exact le_refl _
  refine ⟨i,body,env,degree,key,cut,fresh,p,s,u,v,equal,wf,typed,rank,inside,
    graph,denied,le_trans below large,above,le_trans pairBelow box,
    mask,keep,left,right,table,atoms,matching,OwnReady.lower ready below,?_,continued⟩
  intro j other otherEnv small admitted otherKey
  exact safe j other otherEnv (lt_of_lt_of_le small below) admitted otherKey

/-- Every finite request is answered in an actual atomic response;
the selected source point remains in the one original prefix. -/
theorem answer
    {binder body env parentDegree : M}
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h r seedP seedS) k old)
    (marked : mark seedP (atom 4 binder body) env)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 binder body) parentDegree) (inside : le parentDegree r)
    (small : lt (pair (atom 4 binder body) env) k)
    (denied : ¬ mark old (atom 4 binder body) env)
    (requested : M) :
    ∃ point, lt point k ∧ Stage h r seedP seedS k old point requested := by
  let queryBox := pair requested requested
  obtain ⟨conditionCut,base,p₀,s₀,u₀,v₀,after,oldRoom,source₀,keep₀,
    left₀,right₀,table₀,atoms₀,oldMatching,conditionStable⟩ :=
    AtomicResponses.continueAt stable (add requested queryBox)
  have queryRoom : le queryBox conditionCut :=
    le_trans (le_add_left requested queryBox) after
  have noParent : ¬ mark base (atom 4 binder body) env :=
    fun yes => denied ((oldMatching (pair (atom 4 binder body) env) small).mpr yes)
  obtain ⟨closed,records,_,selected,selectedBelow⟩ :=
    VisibleResponses.select (seedS := seedS) (nodes := k) (k := conditionCut)
      marked wf typed rank inside small noParent
  have selectedInside : le selected.degree r := le_trans selectedBelow inside
  have selectedSmall := (records.healthy _ selected.member).1
  have selectedGood := ResponseSaturation.Good.unpack (records.healthy _ selected.member).2
  have selectedDenied : ¬ mark old (atom 4 selected.binder selected.body) selected.env :=
    fun yes => selected.denied ((oldMatching _ selectedSmall).mp yes)
  have own : OwnReady h requested selected.key base := by
    intro head tail queryEnv hh ht he law admitted graph
    exact records.clause selected (AtomicResponses.toResponse conditionStable)
      oldRoom law admitted (lt_of_lt_of_le (pair_lt_pair ht he) queryRoom) graph
  obtain ⟨threshold,safeAt⟩ := selectedGood.2.2.auxiliaryBound
    selectedGood.1 selectedGood.2.1 selected.rank selectedInside selected.graph requested
  obtain ⟨cut,fresh,p,s,u,v,afterRequest,above,source,keep,left,right,
    table,atoms,matching,continued⟩ :=
    AtomicResponses.continueAt conditionStable (add requested threshold)
  have afterThreshold : le threshold cut :=
    le_trans (le_add_left requested threshold) afterRequest
  have newOwn : OwnReady h requested selected.key fresh := by
    intro head tail queryEnv hh ht he law admitted graph
    have pointSmall : lt (pair tail queryEnv) conditionCut :=
      lt_of_lt_of_le (pair_lt_pair ht he) queryRoom
    exact (matching (pair tail queryEnv) pointSmall).mp
      (own head tail queryEnv hh ht he law admitted graph)
  have noNegative := safeAt cut fresh p s u v afterThreshold
    source keep left right table matching
  refine ⟨pair (atom 4 selected.binder selected.body) selected.env,selectedSmall,
    selected.binder,selected.body,selected.env,selected.degree,selected.key,
    cut,fresh,p,s,u,v,rfl,selectedGood.1,selectedGood.2.1,selected.rank,selectedInside,
    selected.graph,selectedDenied,le_trans (le_add_right requested threshold) afterRequest,
    le_trans oldRoom above,le_trans queryRoom above,source,keep,left,right,table,atoms,
    oldMatching.trans (matching.restrict oldRoom),newOwn,noNegative,continued⟩

/-- The PA finite-persistence argument fixes an actual source point,
while all finite own-row requests remain answerable. It does not
identify the responding predicate with one at the original prefix. -/
theorem choose
    {binder body env parentDegree : M}
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h r seedP seedS) k old)
    (marked : mark seedP (atom 4 binder body) env)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 binder body) parentDegree) (inside : le parentDegree r)
    (small : lt (pair (atom 4 binder body) env) k)
    (denied : ¬ mark old (atom 4 binder body) env) :
    ∃ point, lt point k ∧ ∀ requested,
      Stage h r seedP seedS k old point requested := by
  have down (point larger smaller : M) (below : le smaller larger) :
      Stage h r seedP seedS k old point larger →
        Stage h r seedP seedS k old point smaller :=
    fun source => Stage.lower source below
  exact Choice.persistent (stageDefined h r seedP seedS k old) down k
    (fun requested => answer stable marked wf typed rank inside small denied requested)

def Cofinal (h r seedP seedS k old key : M) :=
  ∀ requested, ∃ cut fresh p s u v,
    le requested cut ∧ le k cut ∧ le (pair requested requested) cut ∧
    Mask h cut p s ∧ Free.Includes seedP seedS p s ∧
    RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
    GlobalFiniteTable h u v cut fresh ∧ AtomicResponses.AtomicTable h cut fresh ∧
    ExtendibleTables.Prefix k old fresh ∧ OwnReady h requested key fresh ∧
    ResponsePrefixes.NoNegativeBelow h requested s key ∧
    ExtendibleTables.Extendible (AtomicResponses.Family h r seedP seedS) cut fresh

theorem chooseCofinal
    {binder sourceBody sourceEnv parentDegree : M}
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h r seedP seedS) k old)
    (marked : mark seedP (atom 4 binder sourceBody) sourceEnv)
    (wf : WF sourceBody) (typed : Assignment.Admissible (names h) sourceEnv)
    (rank : Degree (atom 4 binder sourceBody) parentDegree) (inside : le parentDegree r)
    (small : lt (pair (atom 4 binder sourceBody) sourceEnv) k)
    (denied : ¬ mark old (atom 4 binder sourceBody) sourceEnv) :
    ∃ i body env degree key,
      lt (pair (atom 4 i body) env) k ∧ WF body ∧
      Assignment.Admissible (names h) env ∧
      Degree (atom 4 i body) degree ∧ le degree r ∧
      Key.Graph (num 0) env (atom 4 i body) key ∧
      ¬ mark old (atom 4 i body) env ∧
      Cofinal h r seedP seedS k old key := by
  obtain ⟨point,pointSmall,persistent⟩ :=
    choose stable marked wf typed rank inside small denied
  obtain ⟨i,body,env,degree,key,cut,fresh,p,s,u,v,equal,formed,admitted,atDegree,
    below,graph,falseHead,_⟩ := persistent (num 0)
  refine ⟨i,body,env,degree,key,?_,formed,admitted,atDegree,below,graph,falseHead,?_⟩
  · simpa only [equal] using pointSmall
  intro requested
  obtain ⟨j,other,otherEnv,otherDegree,otherKey,later,table,a,d,x,y,
    otherEqual,_,_,_,_,otherGraph,_,large,above,box,mask,keep,left,right,
    joint,atoms,matching,ready,safe,continued⟩ := persistent requested
  have heads := pair_inj (equal.symm.trans otherEqual)
  have binders : i = j := (pair_inj (pair_inj heads.1).2).1
  have bodies : body = other := (pair_inj (pair_inj (pair_inj heads.1).2).2).1
  have environments : env = otherEnv := heads.2
  subst j other otherEnv
  have keys : key = otherKey := Key.unique graph otherGraph
  subst otherKey
  exact ⟨later,table,a,d,x,y,large,above,box,mask,keep,left,right,
    joint,atoms,matching,ready,safe,continued⟩

#print axioms ownReadyDefined
#print axioms stageDefined
#print axioms answer
#print axioms choose
#print axioms chooseCofinal
end LTF.RULES.RankTail.OwnResponses
