import LTF.RULES.RankTailActualTruth
import LTF.RULES.RankTailBudget

/-! Responses for one fixed internal range of values. The range is
part of the predicate and is never silently enlarged. Instantiation
and self-instantiation consume bounds proved from the actual lookup
and the syntactic source-point window. -/
namespace LTF.RULES.RankTail.BoundedResponses
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst)
variable {M : Type} [Ops M] [IsPA M]
variable {F G : M → M → Prop}
variable {h r seedP seedS values k old later fresh i body env key : M}

def Responds (F : M → M → Prop) (h values k old i body env : M) :=
  ∀ value updated, lt value values → names h value → Next env i value updated →
    RelativeResponses.EventuallyTrue F k old body updated

theorem respondsDefined (defined : Definable₂ F) (h values k old i : M) :
    Definable₂ (Responds F h values k old i) := by
  unfold Definable₂ Responds
  apply dp_all
  apply dp_all
  exact dp_imp (dp_lt (dt_var 1) (dt_const values))
    (dp_imp (app₁ (Tower.defined h) (dt_var 1))
      (dp_imp (nextDef (dt_var 3) (dt_const i) (dt_var 1) (dt_var 0))
        (app₂ (RelativeResponses.eventuallyDefined defined k old)
          (dt_var 2) (dt_var 0))))

theorem responseUniform (defined : Definable₂ F) (h values k old : M) :
    Definable₃ (Responds F h values k old) := by
  unfold Definable₃ Responds
  apply dp_all
  apply dp_all
  exact dp_imp (dp_lt (dt_var 1) (dt_const values))
    (dp_imp (app₁ (Tower.defined h) (dt_var 1))
      (dp_imp (nextDef (dt_var 4) (dt_var 2) (dt_var 1) (dt_var 0))
        (app₂ (RelativeResponses.eventuallyDefined defined k old)
          (dt_var 3) (dt_var 0))))

theorem ofTotal (source : RelativeResponses.Responds F h k old i body env) :
    Responds F h values k old i body env :=
  fun value updated _ domain next => source value updated domain next

theorem Responds.after (source : Responds F h values k old i body env)
    (inside : le k later) (history : ExtendibleTables.Prefix k old fresh) :
    Responds F h values later fresh i body env :=
  fun value updated below domain next =>
    (source value updated below domain next).after inside history

theorem Responds.restrict (source : Responds F h values k old i body env)
    (use : ∀ cut table, G cut table → F cut table) :
    Responds G h values k old i body env :=
  fun value updated below domain next =>
    (source value updated below domain next).restrict use

theorem Responds.smaller {limited : M}
    (source : Responds F h values k old i body env) (inside : le limited values) :
    Responds F h limited k old i body env :=
  fun value updated below domain next =>
    source value updated (lt_of_lt_of_le below inside) domain next

/-- Any actual coordinate lookup is an allowed selector value.
Its upper bound depends only on the original universal point window,
including for nonstandard names and environments. -/
theorem lookupBelow {nodes j a e name value : M}
    (small : lt (pair (atom 4 j a) e) nodes)
    (lookup : Lookup e name value) :
    lt value (prefixWitnessLimit nodes) := by
  have parts := sourcePointParts small
  exact lt_of_lt_of_le
    (selectorSmall (Tower.available j a e name value lookup))
    (witnessLimitBelow (le_of_lt parts.2.2) (le_of_lt parts.2.1))

theorem Responds.instanceAt
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (source : Responds F h values k old i body env)
    (stable : ExtendibleTables.Extendible F k old)
    (formed : WF body) (typed : Assignment.Admissible (names h) env)
    (first : Key.Graph (num 0) env (atom 4 i body) key)
    {j name a result aliasEnv nodes : M}
    (wf : WF a) (safe : Safe j name a) (sub : Subst j name a result)
    (admitted : Assignment.Admissible (names h) aliasEnv)
    (second : Key.Graph (num 0) aliasEnv (atom 4 j a) key)
    (node : lt (pair (atom 4 j a) aliasEnv) nodes)
    (room : le (prefixWitnessLimit nodes) values)
    (small : lt (pair result aliasEnv) k) :
    mark old result aliasEnv := by
  have binders := Patch.sameBinder first second
  subst j
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup aliasEnv name
  have below : lt value values :=
    lt_of_lt_of_le (lookupBelow node lookup) room
  have domain : names h value := admitted name value lookup
  obtain ⟨updated,next⟩ := Choice.nextExists env i value
  obtain ⟨bodyKey,bodyGraph,resultGraph⟩ :=
    Patch.instantiateAlias formed wf first second safe sub lookup next
  exact RelativeResponses.EventuallyTrue.atPrefix stable
    (RelativeResponses.EventuallyTrue.sameKey actual
      (source value updated below domain next) formed (RawTree.substWF wf sub)
      (Assignment.preserves typed domain next.1) admitted bodyGraph resultGraph) small

theorem Responds.selfAt
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (source : Responds F h values k old i body env)
    (stable : ExtendibleTables.Extendible F k old)
    (formed : WF body) (typed : Assignment.Admissible (names h) env)
    (first : Key.Graph (num 0) env (atom 4 i body) key)
    {j a aliasEnv nodes : M}
    (wf : WF a) (admitted : Assignment.Admissible (names h) aliasEnv)
    (second : Key.Graph (num 0) aliasEnv (atom 4 j a) key)
    (node : lt (pair (atom 4 j a) aliasEnv) nodes)
    (room : le (prefixWitnessLimit nodes) values)
    (small : lt (pair a aliasEnv) k) : mark old a aliasEnv := by
  have binders := Patch.sameBinder first second
  subst j
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup aliasEnv i
  have below : lt value values :=
    lt_of_lt_of_le (lookupBelow node lookup) room
  have domain : names h value := admitted i value lookup
  obtain ⟨updated,next⟩ := Choice.nextExists env i value
  have own : Assignment.Change aliasEnv i value aliasEnv :=
    ⟨lookup,fun _ _ _ read => read⟩
  obtain ⟨scope,protectedKey,header,adds,bodyGraph⟩ := first.all
  have other : Key.Graph (num 0) aliasEnv (atom 4 i a)
      (atom 4 (Key.boundKey i) protectedKey) := by
    rw [header] at second
    exact second
  obtain ⟨otherBody,otherScope,shape,otherAdds,otherGraph⟩ := other.outputAll
  have bodies : a = otherBody := (pair_inj (pair_inj (pair_inj shape).2).2).1
  subst otherBody
  have moved := otherGraph.changeScope
    (fun n => (otherAdds n).trans (adds n).symm)
  obtain ⟨bodyKey,updatedGraph⟩ := Key.total updated body (num 0)
  obtain ⟨otherKey,aliasGraph⟩ := Key.total aliasEnv a (num 0)
  have same := Key.release formed adds next.1 own bodyGraph moved updatedGraph aliasGraph
  exact RelativeResponses.EventuallyTrue.atPrefix stable
    (RelativeResponses.EventuallyTrue.sameKey actual
      (source value updated below domain next) formed wf
      (Assignment.preserves typed domain next.1) admitted updatedGraph
      (same.symm ▸ aliasGraph)) small

#print axioms responseUniform
#print axioms lookupBelow
#print axioms Responds.instanceAt
#print axioms Responds.selfAt
end LTF.RULES.RankTail.BoundedResponses
