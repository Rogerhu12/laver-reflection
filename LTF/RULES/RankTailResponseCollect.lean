import LTF.RULES.RankTailResponsePattern

/-! All positive responses in one finite code share a single
threshold for an internal finite interval of actual values. The
threshold is fixed before the future table and its representation. -/
namespace LTF.RULES.RankTail.RelativeResponses.Pattern
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h historyCut current code nodes anchor initial : M}

def Replies (F : M → M → Prop)
    (h historyCut current code valueLimit point cut : M) :=
  bit code point → ∀ i body env,
    point = pair (atom 4 i body) env →
    ∀ value, lt value valueLimit → names h value →
      ∀ updated fresh, Choice.Next env i value updated →
        F cut fresh → ExtendibleTables.Prefix historyCut current fresh →
        mark fresh body updated

theorem repliesDefined (defined : Definable₂ F)
    (h historyCut current code valueLimit : M) :
    Definable₂ (Replies F h historyCut current code valueLimit) := by
  unfold Definable₂ Replies atom
  repeat' first
    | apply app₂ defined
    | apply app₂ (ExtendibleTables.prefixDefined historyCut)
    | apply app₁ (Tower.defined h)
    | apply nextDef
    | apply dp_mark
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_imp
    | apply dp_all

theorem collectReplies (defined : Definable₂ F)
    (healthy : ∀ point, bit code point → Good F h historyCut current point)
    (valueLimit : M) :
    ∃ bound, ∀ cut, le bound cut → ∀ i body env,
      mark code (atom 4 i body) env →
      ∀ value, lt value valueLimit → names h value →
        ∀ updated fresh, Choice.Next env i value updated →
          F cut fresh → ExtendibleTables.Prefix historyCut current fresh →
          mark fresh body updated := by
  let Ready := Replies F h historyCut current code valueLimit
  have every (point : M) : Cutoff.Large (Ready point) := by
    by_cases hit : bit code point
    · obtain ⟨i,body,env,equal,_,_,response⟩ := healthy point hit
      subst point
      obtain ⟨bound,ready⟩ := Responds.uniform defined response valueLimit
      refine ⟨bound,?_⟩
      intro cut large _ j other otherEnv same
      have points := pair_inj same
      have binders := (pair_inj (pair_inj points.1).2).1
      have bodies := (pair_inj (pair_inj (pair_inj points.1).2).2).1
      simpa only [binders,bodies,points.2] using ready cut large
    · exact ⟨num 0,fun _ _ present => (hit present).elim⟩
  obtain ⟨threshold,allPoints⟩ := Cutoff.collect code Ready
    (repliesDefined defined h historyCut current code valueLimit) every
  refine ⟨S threshold,?_⟩
  intro cut large i body env hit
  exact allPoints cut (lt_of_lt_of_le (lt_succ_self threshold) large)
    (pair (atom 4 i body) env) (Names.bit_lt hit) hit i body env rfl

theorem Saturated.uniformReplies
    (state : Saturated F h nodes anchor initial)
    (defined : Definable₂ F) (valueLimit : M) :
    ∃ bound, ∀ cut, le bound cut → ∀ i body env,
      mark state.code (atom 4 i body) env →
      ∀ value, lt value valueLimit → names h value →
        ∀ updated fresh, Choice.Next env i value updated →
          F cut fresh → ExtendibleTables.Prefix state.cut state.table fresh →
          mark fresh body updated :=
  collectReplies defined (fun point hit => ((state.records point).mp hit).2) valueLimit

#print axioms collectReplies
#print axioms Saturated.uniformReplies
end LTF.RULES.RankTail.RelativeResponses.Pattern
