import LTF.RULES.RankTailOwnResponses
import LTF.RULES.RankTailRefutationPersistent
import LTF.RULES.RankTailRefutationProjection

/-! Fix the complete failure graph and both full point projections
without forgetting the actual simultaneous own-row responses.
Later masks may vary; the finite coefficients and old history do not. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut limit graph a d : M}

/-- The requested box controls the own clauses and negative safety.
The actual mask and its table may be larger than that box. -/
def Family (h r seedP seedS k old l base rows goalCut columns q chosen keyCut
    limit graph a d requested table : M) :=
  ∃ actual p s u v,
    le requested actual ∧ le l actual ∧ le goalCut actual ∧ le limit actual ∧
    le (pair requested requested) actual ∧
    Mask h actual p s ∧ Free.Includes seedP seedS p s ∧
    RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
    GlobalFiniteTable h u v actual table ∧ AtomicResponses.AtomicTable h actual table ∧
    ExtendibleTables.Prefix l base table ∧
    Record h rows goalCut k columns q chosen old keyCut u v graph ∧
    WindowProjection.Cut limit u a ∧ WindowProjection.Cut limit v d ∧
    OwnResponses.OwnReady h requested chosen table ∧
    ResponsePrefixes.NoNegativeBelow h requested s chosen

theorem familyDefined (h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d : M) :
    Definable₂ (Family h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d) := by
  unfold Definable₂ Family Free.Includes ResponsePrefixes.NoNegativeBelow atom le
  repeat' first
    | apply app₃ (recordDefined h rows goalCut k columns q chosen old keyCut)
    | apply app₂ (WindowProjection.cutDefined limit)
    | apply app₃ (OwnResponses.ownReadyDefined h)
    | apply app₄ (tableDefined h)
    | apply app₂ (AtomicResponses.atomicDefined h)
    | apply app₂ (ExtendibleTables.prefixDefined l)
    | apply app₄ Key.defGraph
    | apply SelfInner.admittedDef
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

theorem Family.restrict {smaller requested table : M}
    (source : Family h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d requested table) (below : le smaller requested) :
    Family h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d smaller table := by
  obtain ⟨actual,p,s,u,v,large,above,goalRoom,windowRoom,box,mask,keep,left,right,
    joint,atoms,matching,record,positive,negative,ready,safe⟩ := source
  have pairBelow : le (pair smaller smaller) (pair requested requested) := by
    rcases below with low | equal
    · exact .inl (pair_lt_pair low low)
    · rw [equal]
      exact le_refl _
  refine ⟨actual,p,s,u,v,le_trans below large,above,goalRoom,windowRoom,
    le_trans pairBelow box,mask,keep,left,right,joint,atoms,matching,record,
    positive,negative,OwnResponses.OwnReady.lower ready below,?_⟩
  intro i body env small typed origin
  exact safe i body env (lt_of_lt_of_le small below) typed origin

theorem familyClosed (h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d : M) :
    ExtendibleTables.Closed (Family h r seedP seedS k old l base rows goalCut
      columns q chosen keyCut limit graph a d) :=
  fun small source => source.restrict small

def Stage (h r seedP seedS k old l base rows goalCut columns q chosen keyCut
    limit code requested : M) :=
  ∃ graph a d, code = pair graph (pair a d) ∧
    lt graph (graphBound goalCut rows columns q keyCut) ∧
    lt a (pow (num 2) limit) ∧ lt d (pow (num 2) limit) ∧
    ∃ table, Family h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d requested table

theorem stageDefined (h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit : M) :
    Definable₂ (Stage h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit) := by
  unfold Definable₂ Stage Family Free.Includes ResponsePrefixes.NoNegativeBelow atom le
  repeat' first
    | apply app₃ (recordDefined h rows goalCut k columns q chosen old keyCut)
    | apply app₂ (WindowProjection.cutDefined limit)
    | apply app₃ (OwnResponses.ownReadyDefined h)
    | apply app₄ (tableDefined h)
    | apply app₂ (AtomicResponses.atomicDefined h)
    | apply app₂ (ExtendibleTables.prefixDefined l)
    | apply app₄ Key.defGraph
    | apply SelfInner.admittedDef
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

theorem Stage.lower {code requested smaller : M}
    (source : Stage h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit code requested) (below : le smaller requested) :
    Stage h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit code smaller := by
  obtain ⟨graph,a,d,equal,smallGraph,smallA,smallD,table,good⟩ := source
  exact ⟨graph,a,d,equal,smallGraph,smallA,smallD,table,good.restrict below⟩

/-- Finite persistence is applied to one actual triple, not
separately chosen graphs and supports. Its interval is independent
of every later mask code and table. -/
theorem fix
    (responses : OwnResponses.Cofinal h r seedP seedS l base chosen)
    (certificates : ∀ later p s u v : M,
      le goalCut later → Mask h later p s → Free.Includes seedP seedS p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      ∃ graph, Certificate h u v rows goalCut k columns q chosen old keyCut graph) :
    ∃ graph a d,
      lt graph (graphBound goalCut rows columns q keyCut) ∧
      lt a (pow (num 2) limit) ∧ lt d (pow (num 2) limit) ∧
      ∀ requested, ∃ table,
        Family h r seedP seedS k old l base rows goalCut columns q chosen
          keyCut limit graph a d requested table := by
  let bound := pair (graphBound goalCut rows columns q keyCut)
    (pair (pow (num 2) limit) (pow (num 2) limit))
  have finite (requested : M) :
      ∃ code, lt code bound ∧
        Stage h r seedP seedS k old l base rows goalCut columns q chosen
          keyCut limit code requested := by
    let request := add requested (add goalCut limit)
    have lower : le requested request := le_add_right requested (add goalCut limit)
    obtain ⟨actual,table,p,s,u,v,large,above,box,mask,keep,left,right,
      joint,atoms,matching,ready,safe,_⟩ := responses request
    have goalRoom : le goalCut actual := le_trans
      (le_trans (le_add_right goalCut limit) (le_add_left requested (add goalCut limit))) large
    have windowRoom : le limit actual := le_trans
      (le_trans (le_add_left goalCut limit) (le_add_left requested (add goalCut limit))) large
    have pairBelow : le (pair requested requested) (pair request request) := by
      rcases lower with low | equal
      · exact .inl (pair_lt_pair low low)
      · rw [equal]
        exact le_refl _
    obtain ⟨graph,certificate⟩ :=
      certificates actual p s u v goalRoom mask keep left right
    obtain ⟨a,smallA,positive⟩ := WindowProjection.cut limit u
    obtain ⟨d,smallD,negative⟩ := WindowProjection.cut limit v
    refine ⟨pair graph (pair a d),
      pair_lt_pair certificate.bounded (pair_lt_pair smallA smallD),
      graph,a,d,rfl,certificate.bounded,smallA,smallD,table,
      actual,p,s,u,v,le_trans lower large,above,goalRoom,windowRoom,
      le_trans pairBelow box,mask,keep,left,right,joint,atoms,matching,
      certificate.record,positive,negative,OwnResponses.OwnReady.lower ready lower,?_⟩
    intro i body env small typed origin
    exact safe i body env (lt_of_lt_of_le small lower) typed origin

  have down (code requested smaller : M) (below : le smaller requested) :
      Stage h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit code requested →
      Stage h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit code smaller := fun source => source.lower below
  obtain ⟨code,_,persistent⟩ := Choice.persistent
    (stageDefined h r seedP seedS k old l base rows goalCut columns q chosen keyCut limit)
    down bound finite
  obtain ⟨graph,a,d,equal,smallGraph,smallA,smallD,_⟩ := persistent (num 0)
  refine ⟨graph,a,d,smallGraph,smallA,smallD,?_⟩
  intro requested
  obtain ⟨otherGraph,otherA,otherD,otherEqual,_,_,_,table,good⟩ := persistent requested
  have outside := pair_inj (equal.symm.trans otherEqual)
  have inside := pair_inj outside.2
  have graphs : graph = otherGraph := outside.1
  have positive : a = otherA := inside.1
  have negative : d = otherD := inside.2
  subst otherGraph otherA otherD
  exact ⟨table,good⟩

#print axioms familyDefined
#print axioms familyClosed
#print axioms stageDefined
#print axioms fix
end LTF.RULES.RankTail.FiniteRefutation.Pinned
