import LTF.RULES.RankTailBoundedResponse
import LTF.RULES.RankTailResponseMinimum

/-! Internal least response selection for one fixed range of actual
values. Every candidate retains an extendible history in the same
family. The node window and the value range stay separate and fixed. -/
namespace LTF.RULES.RankTail.BoundedResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open RelativeResponses (AtDegree)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h values nodes k old point degree : M}

def Good (F : M → M → Prop) (h values cut table point : M) :=
  ∃ i body env, point = pair (atom 4 i body) env ∧ WF body ∧
    Assignment.Admissible (names h) env ∧ Responds F h values cut table i body env

def Possible (F : M → M → Prop) (h values nodes k old degree : M) :=
  ∃ point cut table, lt point nodes ∧ AtDegree point degree ∧
    ¬ bit old point ∧ le k cut ∧ ExtendibleTables.Prefix k old table ∧
    ExtendibleTables.Extendible F cut table ∧ Good F h values cut table point

theorem goodUniform (defined : Definable₂ F) (h values : M) :
    Definable₃ (Good F h values) := by
  unfold Definable₃ Good Responds atom
  repeat' first
    | apply app₄ (RelativeResponses.eventualUniform defined)
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₁ (Tower.defined h)
    | apply nextDef
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem possibleDefined (defined : Definable₂ F) (h values nodes k old : M) :
    Definable (Possible F h values nodes k old) := by
  unfold Definable Possible
  apply dp_ex
  apply dp_ex
  apply dp_ex
  apply dp_and (dp_lt (dt_var 2) (dt_const nodes))
  apply dp_and (app₂ RelativeResponses.atDegreeDefined (dt_var 2) (dt_var 3))
  apply dp_and (dp_not (dp_bit (dt_const old) (dt_var 2)))
  apply dp_and (dp_or (dp_lt (dt_const k) (dt_var 1))
    (dp_eq (dt_const k) (dt_var 1)))
  apply dp_and (app₂ (ExtendibleTables.prefixDefined k)
    (dt_const old) (dt_var 0))
  exact dp_and
    (app₂ (ExtendibleTables.defined defined) (dt_var 1) (dt_var 0))
    (app₃ (goodUniform defined h values) (dt_var 1) (dt_var 0) (dt_var 2))

structure Minimum (F : M → M → Prop) (h values nodes k old : M) where
  binder : M
  body : M
  env : M
  degree : M
  key : M
  historyCut : M
  history : M
  small : lt (pair (atom 4 binder body) env) nodes
  formed : WF body
  typed : Assignment.Admissible (names h) env
  rank : Degree (atom 4 binder body) degree
  graph : Key.Graph (num 0) env (atom 4 binder body) key
  denied : ¬ mark old (atom 4 binder body) env
  above : le k historyCut
  matching : ExtendibleTables.Prefix k old history
  stable : ExtendibleTables.Extendible F historyCut history
  response : Responds F h values historyCut history binder body env
  least : ∀ other, Possible F h values nodes k old other → ¬ lt other degree

theorem select (defined : Definable₂ F)
    (witness : Possible F h values nodes k old degree) :
    Nonempty (Minimum F h values nodes k old) := by
  obtain ⟨degree,⟨point,cut,table,small,rank,denied,above,matching,stable,good⟩,least⟩ :=
    Names.least (possibleDefined defined h values nodes k old) degree witness
  obtain ⟨i,body,env,equal,wf,typed,response⟩ := good
  subst point
  obtain ⟨key,graph⟩ := Key.total env (atom 4 i body) (num 0)
  exact ⟨{
    binder := i, body := body, env := env, degree := degree, key := key,
    historyCut := cut, history := table, small := small, formed := wf,
    typed := typed, rank := rank.forHead, graph := graph, denied := denied,
    above := above, matching := matching, stable := stable, response := response,
    least := fun other possible lower => least other lower possible
  }⟩

theorem fromResponse (defined : Definable₂ F)
    (stable : ExtendibleTables.Extendible F k old)
    {i body env : M}
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree)
    (denied : ¬ mark old (atom 4 i body) env)
    (response : Responds F h values k old i body env) :
    ∃ selected : Minimum F h values nodes k old, le selected.degree degree := by
  have possible : Possible F h values nodes k old degree :=
    ⟨pair (atom 4 i body) env,k,old,small,⟨i,body,env,rfl,rank⟩,denied,
      le_refl k,ExtendibleTables.Prefix.refl k old,stable,
      i,body,env,rfl,wf,typed,response⟩
  obtain ⟨selected⟩ := select defined possible
  exact ⟨selected,le_of_not_lt (selected.least degree possible)⟩

theorem Minimum.noLowerAt (selected : Minimum F h values nodes k old)
    {cut table i body env other : M}
    (above : le k cut) (history : ExtendibleTables.Prefix k old table)
    (stable : ExtendibleTables.Extendible F cut table)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) other)
    (denied : ¬ mark old (atom 4 i body) env)
    (response : Responds F h values cut table i body env) :
    ¬ lt other selected.degree :=
  selected.least other
    ⟨pair (atom 4 i body) env,cut,table,small,⟨i,body,env,rfl,rank⟩,
      denied,above,history,stable,i,body,env,rfl,wf,typed,response⟩

/-- A smaller response found later on the selected actual history
was already eligible for the original least-degree choice. -/
theorem Minimum.lowerTrue (selected : Minimum F h values nodes k old)
    {cut table i body env other : M}
    (above : le selected.historyCut cut)
    (history : ExtendibleTables.Prefix selected.historyCut selected.history table)
    (stable : ExtendibleTables.Extendible F cut table)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) other)
    (lower : lt other selected.degree)
    (response : Responds F h values cut table i body env) :
    mark old (atom 4 i body) env := by
  apply Classical.byContradiction
  intro denied
  exact selected.noLowerAt (le_trans selected.above above)
    (selected.matching.trans (history.restrict selected.above))
    stable small wf typed rank denied response lower

#print axioms goodUniform
#print axioms possibleDefined
#print axioms select
#print axioms fromResponse
#print axioms Minimum.lowerTrue
end LTF.RULES.RankTail.BoundedResponses
