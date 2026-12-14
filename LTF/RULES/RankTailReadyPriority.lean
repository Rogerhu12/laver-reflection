import LTF.RULES.RankTailRaiseEncoding
import LTF.RULES.RankTailOwnCofinalDef
import LTF.RULES.RankTailPrefixChoice

/-! Choose the least actual prepared response degree before fixing
its finite refutation. All observation and source data stay fixed. -/
namespace LTF.RULES.RankTail.ReadyPriority
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old degree : M}

def Possible (h r seedP seedS k old degree : M) :=
  ∃ i body env key l base,
    lt (pair (atom 4 i body) env) k ∧ WF body ∧
    Assignment.Admissible (names h) env ∧
    Degree (atom 4 i body) degree ∧ le degree r ∧
    Key.Graph (num 0) env (atom 4 i body) key ∧
    ¬ mark old (atom 4 i body) env ∧
    le k l ∧ ExtendibleTables.Prefix k old base ∧
    OwnResponses.Cofinal h r seedP seedS l base key

theorem possibleDefined (h r seedP seedS k old : M) :
    Definable (Possible h r seedP seedS k old) := by
  unfold Definable Possible atom le
  repeat' first
    | apply app₃ (OwnResponses.cofinalDefined h r seedP seedS)
    | apply app₂ (ExtendibleTables.prefixDefined k)
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₂ KeyDegree.defined
    | apply app₄ Key.defGraph
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_ex

structure Minimum (h r seedP seedS k old : M) where
  degree : M
  binder : M
  body : M
  env : M
  key : M
  conditionCut : M
  condition : M
  small : lt (pair (atom 4 binder body) env) k
  formed : WF body
  typed : Assignment.Admissible (names h) env
  rank : Degree (atom 4 binder body) degree
  within : le degree r
  graph : Key.Graph (num 0) env (atom 4 binder body) key
  denied : ¬ mark old (atom 4 binder body) env
  above : le k conditionCut
  matching : ExtendibleTables.Prefix k old condition
  responses : OwnResponses.Cofinal h r seedP seedS conditionCut condition key
  least : ∀ other, Possible h r seedP seedS k old other → ¬ lt other degree

theorem select (witness : Possible h r seedP seedS k old degree) :
    Nonempty (Minimum h r seedP seedS k old) := by
  obtain ⟨degree,⟨i,body,env,key,l,base,small,wf,typed,rank,within,
    graph,denied,above,matching,responses⟩,least⟩ :=
    Names.least (possibleDefined h r seedP seedS k old) degree witness
  exact ⟨{
    degree := degree, binder := i, body := body, env := env, key := key,
    conditionCut := l, condition := base, small := small, formed := wf,
    typed := typed, rank := rank, within := within, graph := graph,
    denied := denied, above := above, matching := matching, responses := responses,
    least := fun other possible lower => least other lower possible
  }⟩

theorem fromParent {i body env parentDegree : M}
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h r seedP seedS) k old)
    (marked : mark seedP (atom 4 i body) env)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) parentDegree) (within : le parentDegree r)
    (small : lt (pair (atom 4 i body) env) k)
    (denied : ¬ mark old (atom 4 i body) env) :
    Nonempty (Minimum h r seedP seedS k old) := by
  obtain ⟨j,other,otherEnv,degree,key,point,formed,admitted,atDegree,
    below,graph,falseHead,responses⟩ :=
    OwnResponses.chooseCofinal stable marked wf typed rank within small denied
  exact select ⟨j,other,otherEnv,key,k,old,point,formed,admitted,atDegree,
    below,graph,falseHead,le_refl k,ExtendibleTables.Prefix.refl k old,responses⟩

theorem Minimum.possible (selected : Minimum h r seedP seedS k old) :
    Possible h r seedP seedS k old selected.degree :=
  ⟨selected.binder,selected.body,selected.env,selected.key,
    selected.conditionCut,selected.condition,selected.small,selected.formed,
    selected.typed,selected.rank,selected.within,selected.graph,selected.denied,
    selected.above,selected.matching,selected.responses⟩

theorem Minimum.conditionDenied (selected : Minimum h r seedP seedS k old) :
    ¬ mark selected.condition (atom 4 selected.binder selected.body) selected.env :=
  fun yes => selected.denied ((selected.matching _ selected.small).mpr yes)

theorem Minimum.universal (selected : Minimum h r seedP seedS k old) :
    Coded.UniversalAt selected.degree selected.key :=
  ⟨Truncate.universalKey selected.graph,
    atom 4 selected.binder selected.body,selected.env,
    RawTree.wfAllIntro selected.binder selected.formed,selected.graph,selected.rank⟩

/-- The complete original point-key bound covers all later minimum
candidates, rather than only the first selected key. -/
theorem Minimum.eligible {columns levels : M}
    (selected : Minimum h r seedP seedS k old)
    (best : ResponsePrefixes.Best h r seedP seedS k columns levels old)
    (levelRoom : lt r levels)
    (keyRoom : ∀ c e key, lt (pair c e) k →
      Key.Graph (num 0) e c key → lt key columns) :
    lt selected.degree levels ∧ lt selected.key columns ∧
      Coded.UniversalAt selected.degree selected.key ∧
      ¬ ResponsePrefixes.Valued h k old selected.key ∧
      ResponsePrefixes.Visible h k selected.key := by
  have whole := RawTree.wfAllIntro selected.binder selected.formed
  have visible : ResponsePrefixes.Visible h k selected.key :=
    ⟨atom 4 selected.binder selected.body,selected.env,whole,
      selected.typed,selected.small,selected.graph⟩
  exact ⟨lt_of_le_of_lt selected.within levelRoom,
    keyRoom _ _ _ selected.small selected.graph,selected.universal,
    fun yes => selected.denied
      ((ResponsePrefixes.valuedAt best.stable whole selected.typed
        selected.small selected.graph).mp yes),visible⟩

#print axioms possibleDefined
#print axioms select
#print axioms fromParent
#print axioms Minimum.eligible
end LTF.RULES.RankTail.ReadyPriority
