import LTF.RULES.RankTailRefutationPersistent
import LTF.RULES.RankTailRefutationSeedAt

/-! The observation prefix of the blocked maximum and the larger
prefix carrying current Boolean conditions are independent. The
finite refutation keeps the former; actual continuations retain the
latter literally. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS rows goalCut k columns q chosen old keyCut l base graph : M}

def StageAt
    (h r seedP seedS rows goalCut k columns q chosen old keyCut l base graph requested : M) :=
  ∃ later fresh p s u v,
    le requested later ∧ le l later ∧ le goalCut later ∧
    Mask h later p s ∧ Free.Includes seedP seedS p s ∧
    RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
    GlobalFiniteTable h u v later fresh ∧
    AtomicResponses.AtomicTable h later fresh ∧
    ExtendibleTables.Prefix l base fresh ∧
    Record h rows goalCut k columns q chosen old keyCut u v graph

theorem stageAtDefined
    (h r seedP seedS rows goalCut k columns q chosen old keyCut l base : M) :
    Definable₂
      (StageAt h r seedP seedS rows goalCut k columns q chosen old keyCut l base) := by
  unfold Definable₂ StageAt Free.Includes le
  repeat' first
    | apply app₃ (recordDefined h rows goalCut k columns q chosen old keyCut)
    | apply app₄ (tableDefined h)
    | apply app₂ (AtomicResponses.atomicDefined h)
    | apply app₂ (ExtendibleTables.prefixDefined l)
    | apply maskDef h
    | apply sliceDef
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem StageAt.lower {requested smaller : M}
    (source : StageAt h r seedP seedS rows goalCut k columns q chosen old keyCut
      l base graph requested)
    (below : le smaller requested) :
    StageAt h r seedP seedS rows goalCut k columns q chosen old keyCut l base graph smaller := by
  obtain ⟨later,fresh,p,s,u,v,after,large,room,mask,keep,left,right,table,atoms,matching,record⟩ :=
    source
  exact ⟨later,fresh,p,s,u,v,le_trans below after,large,room,
    mask,keep,left,right,table,atoms,matching,record⟩

/-- The response-prefix condition is fixed before the graph and its
source seed are selected. The certificate still compares assignments
with the original observation prefix k/old. -/
theorem stabilizeAt
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h r seedP seedS) l base)
    (certificates : ∀ later p s u v : M,
      le goalCut later → Mask h later p s →
      Free.Includes seedP seedS p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      ∃ graph, Certificate h u v rows goalCut k columns q chosen old keyCut graph) :
    ∃ graph, lt graph (graphBound goalCut rows columns q keyCut) ∧
      ∀ requested,
        StageAt h r seedP seedS rows goalCut k columns q chosen old keyCut
          l base graph requested := by
  have finite (requested : M) :
      ∃ graph, lt graph (graphBound goalCut rows columns q keyCut) ∧
        StageAt h r seedP seedS rows goalCut k columns q chosen old keyCut
          l base graph requested := by
    obtain ⟨later,fresh,p,s,u,v,after,large,mask,keep,left,right,
      table,atoms,matching,_⟩ :=
      AtomicResponses.continueAt stable (add requested goalCut)
    have enough : le goalCut later := le_trans (le_add_left requested goalCut) after
    obtain ⟨graph,certificate⟩ :=
      certificates later p s u v enough mask keep left right
    exact ⟨graph,certificate.bounded,later,fresh,p,s,u,v,
      le_trans (le_add_right requested goalCut) after,large,enough,
      mask,keep,left,right,table,atoms,matching,certificate.record⟩
  have down (g b smaller : M) (below : le smaller b) :
      StageAt h r seedP seedS rows goalCut k columns q chosen old keyCut l base g b →
        StageAt h r seedP seedS rows goalCut k columns q chosen old keyCut l base g smaller :=
    fun source => StageAt.lower source below
  exact Choice.persistent
    (stageAtDefined h r seedP seedS rows goalCut k columns q chosen old keyCut l base)
    down (graphBound goalCut rows columns q keyCut) finite

/-- Any original observation agreement follows from the actual
larger condition prefix, not from a new semantic assumption. -/
theorem StageAt.oldPrefix {requested : M}
    (source : StageAt h r seedP seedS rows goalCut k columns q chosen old keyCut
      l base graph requested)
    (room : le k l) (original : ExtendibleTables.Prefix k old base) :
    Stage h r seedP seedS rows goalCut k columns q chosen old keyCut graph requested := by
  obtain ⟨later,fresh,p,s,u,v,after,large,enough,mask,keep,left,right,
    table,atoms,matching,record⟩ := source
  exact ⟨later,fresh,p,s,u,v,after,le_trans room large,enough,mask,keep,left,right,
    table,atoms,original.trans (matching.restrict room),record⟩


theorem stabilizeCofinalAt
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h r seedP seedS) l base)
    (certificates : ∀ later p s u v : M,
      le goalCut later → Mask h later p s →
      Free.Includes seedP seedS p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      ∃ graph, Certificate h u v rows goalCut k columns q chosen old keyCut graph) :
    ∃ graph, lt graph (graphBound goalCut rows columns q keyCut) ∧
      CofinalAt h r seedP seedS k old l base rows goalCut columns q chosen keyCut graph := by
  obtain ⟨graph,small,persistent⟩ := stabilizeAt stable certificates
  refine ⟨graph,small,?_⟩
  intro requested
  obtain ⟨later,fresh,p,s,u,v,large,above,_,source,keep,left,right,table,
    atoms,matching,record⟩ := persistent requested
  exact ⟨later,fresh,p,s,u,v,large,above,source,keep,left,right,table,
    atoms,matching,Record.certificate record⟩

#print axioms stageAtDefined
#print axioms stabilizeAt
#print axioms stabilizeCofinalAt
#print axioms StageAt.oldPrefix
end LTF.RULES.RankTail.FiniteRefutation
