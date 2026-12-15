import LTF.RULES.RankTailRelativeResponse
import LTF.RULES.KeyDegree

/-! Least response degree across all actual extendible histories.
The selected witness retains its concrete responding history. -/
namespace LTF.RULES.RankTail.RelativeResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h nodes k old point degree : M}

def Good (F : M → M → Prop) (h cut table point : M) :=
  ∃ i body env, point = pair (atom 4 i body) env ∧ WF body ∧
    Assignment.Admissible (names h) env ∧ Responds F h cut table i body env

def AtDegree (point degree : M) :=
  ∃ i body env, point = pair (atom 4 i body) env ∧ Degree (atom 4 i body) degree

def Possible (F : M → M → Prop) (h nodes k old degree : M) :=
  ∃ point cut table, lt point nodes ∧ AtDegree point degree ∧
    ¬ bit old point ∧ le k cut ∧ ExtendibleTables.Prefix k old table ∧
    ExtendibleTables.Extendible F cut table ∧ Good F h cut table point

theorem eventualUniform (defined : Definable₂ F) :
    Definable₄ (EventuallyTrue F) := by
  unfold Definable₄ EventuallyTrue ExtendibleTables.Prefix le
  repeat' first
    | apply app₂ defined
    | apply dp_bit
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_eq
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_iff
    | apply dp_all
    | apply dp_ex

theorem goodUniform (defined : Definable₂ F) (h : M) :
    Definable₃ (Good F h) := by
  unfold Definable₃ Good Responds atom
  repeat' first
    | apply app₄ (eventualUniform defined)
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₁ (Tower.defined h)
    | apply nextDef
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem atDegreeDefined : Definable₂ (AtDegree (M := M)) := by
  unfold Definable₂ AtDegree atom
  repeat' first
    | apply app₂ KeyDegree.defined
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_ex

theorem possibleDefined (defined : Definable₂ F) (h nodes k old : M) :
    Definable (Possible F h nodes k old) := by
  unfold Definable Possible
  apply dp_ex
  apply dp_ex
  apply dp_ex
  apply dp_and (dp_lt (dt_var 2) (dt_const nodes))
  apply dp_and (app₂ atDegreeDefined (dt_var 2) (dt_var 3))
  apply dp_and (dp_not (dp_bit (dt_const old) (dt_var 2)))
  apply dp_and (dp_or (dp_lt (dt_const k) (dt_var 1))
    (dp_eq (dt_const k) (dt_var 1)))
  apply dp_and (app₂ (ExtendibleTables.prefixDefined k)
    (dt_const old) (dt_var 0))
  exact dp_and
    (app₂ (ExtendibleTables.defined defined) (dt_var 1) (dt_var 0))
    (app₃ (goodUniform defined h) (dt_var 1) (dt_var 0) (dt_var 2))

theorem AtDegree.forHead {i body env : M}
    (rank : AtDegree (pair (atom 4 i body) env) degree) :
    Degree (atom 4 i body) degree := by
  obtain ⟨j,other,otherEnv,equal,actual⟩ := rank
  exact (pair_inj equal).1.symm ▸ actual

structure Minimum (F : M → M → Prop) (h nodes k old : M) where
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
  response : Responds F h historyCut history binder body env
  least : ∀ other, Possible F h nodes k old other → ¬ lt other degree

theorem select (defined : Definable₂ F)
    (witness : Possible F h nodes k old degree) :
    Nonempty (Minimum F h nodes k old) := by
  obtain ⟨degree,⟨point,cut,table,small,rank,denied,above,matching,stable,good⟩,least⟩ :=
    Names.least (possibleDefined defined h nodes k old) degree witness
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
    (response : Responds F h k old i body env) :
    ∃ selected : Minimum F h nodes k old, le selected.degree degree := by
  have possible : Possible F h nodes k old degree :=
    ⟨pair (atom 4 i body) env,k,old,small,⟨i,body,env,rfl,rank⟩,denied,
      le_refl k,ExtendibleTables.Prefix.refl k old,stable,
      i,body,env,rfl,wf,typed,response⟩
  obtain ⟨selected⟩ := select defined possible
  exact ⟨selected,le_of_not_lt (selected.least degree possible)⟩

theorem Minimum.noLowerAt (selected : Minimum F h nodes k old)
    {cut table i body env other : M}
    (above : le k cut) (history : ExtendibleTables.Prefix k old table)
    (stable : ExtendibleTables.Extendible F cut table)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) other)
    (denied : ¬ mark old (atom 4 i body) env)
    (response : Responds F h cut table i body env) :
    ¬ lt other selected.degree :=
  selected.least other
    ⟨pair (atom 4 i body) env,cut,table,small,⟨i,body,env,rfl,rank⟩,
      denied,above,history,stable,i,body,env,rfl,wf,typed,response⟩

/-- A smaller response found later on the selected actual history
was already eligible for the original least-degree choice. -/
theorem Minimum.lowerTrue (selected : Minimum F h nodes k old)
    {cut table i body env other : M}
    (above : le selected.historyCut cut)
    (history : ExtendibleTables.Prefix selected.historyCut selected.history table)
    (stable : ExtendibleTables.Extendible F cut table)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) other)
    (lower : lt other selected.degree)
    (response : Responds F h cut table i body env) :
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
end LTF.RULES.RankTail.RelativeResponses
