import LTF.RULES.RankTailRefutationSeed

/-! A complete finite failure graph can be fixed before choosing any
later response Mask. Its numerical bound is independent of all
response support codes. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS rows goalCut k columns q chosen old keyCut graph : M}

theorem failureSourcesDefined
    (h rows cut k columns q chosen old : M) :
    Definable₄ (fun p s z index : M =>
      Failure h p s rows cut k columns q chosen old z index) := by
  unfold Definable₄ Failure FiniteCut.At
  repeat' first
    | apply app₃ Coded.readUniform
    | apply app₂ (ResponsePrefixes.valuedDefined h k)
    | apply app₁ (visibleDefined h k)
    | apply app₂ Coded.universalAtDefined
    | apply SelfInner.admittedDef
    | apply dp_mark
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_ex

theorem firstSourcesDefined
    (h rows cut k columns q chosen old : M) :
    Definable₄ (fun p s z index : M =>
      First h p s rows cut k columns q chosen old z index) := by
  unfold Definable₄ First
  apply dp_and
    (app₄ (failureSourcesDefined h rows cut k columns q chosen old)
      (dt_var 0) (dt_var 1) (dt_var 2) (dt_var 3))
  apply dp_all
  exact dp_imp (dp_lt (dt_var 0) (dt_var 4))
    (dp_not (app₄ (failureSourcesDefined h rows cut k columns q chosen old)
      (dt_var 1) (dt_var 2) (dt_var 3) (dt_var 0)))

def Record (h rows cut k columns q chosen old keyCut p s graph : M) :=
  lt graph (graphBound cut rows columns q keyCut) ∧
  (∀ entry, bit graph entry ↔
    ∃ z index, entry = pair z index ∧ lt z (pow (num 2) keyCut) ∧
      First h p s rows cut k columns q chosen old z index) ∧
  (∀ z, lt z (pow (num 2) keyCut) → ∃ index, bit graph (pair z index))

theorem Certificate.record {p s cut : M}
    (certificate : Certificate h p s rows cut k columns q chosen old keyCut graph) :
    Record h rows cut k columns q chosen old keyCut p s graph :=
  ⟨certificate.bounded,certificate.encoded,certificate.total⟩

theorem Record.certificate {p s cut : M}
    (record : Record h rows cut k columns q chosen old keyCut p s graph) :
    Certificate h p s rows cut k columns q chosen old keyCut graph :=
  ⟨record.1,record.2.1,record.2.2⟩

theorem recordDefined (h rows cut k columns q chosen old keyCut : M) :
    Definable₃ (Record h rows cut k columns q chosen old keyCut) := by
  unfold Definable₃ Record
  apply dp_and
    (dp_lt (dt_var 2) (dt_const (graphBound cut rows columns q keyCut)))
  apply dp_and
  · apply dp_all
    apply dp_iff (dp_bit (dt_var 3) (dt_var 0))
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (dp_and (dp_lt (dt_var 1) (dt_const (pow (num 2) keyCut)))
        (app₄ (firstSourcesDefined h rows cut k columns q chosen old)
          (dt_var 3) (dt_var 4) (dt_var 1) (dt_var 0)))
  · apply dp_all
    apply dp_imp (dp_lt (dt_var 0) (dt_const (pow (num 2) keyCut)))
    apply dp_ex
    exact dp_bit (dt_var 4) (dt_pair (dt_var 1) (dt_var 0))

def Stage (h r seedP seedS rows goalCut k columns q chosen old keyCut graph requested : M) :=
  ∃ later fresh p s u v,
    le requested later ∧ le k later ∧ le goalCut later ∧
    Mask h later p s ∧ Free.Includes seedP seedS p s ∧
    RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
    GlobalFiniteTable h u v later fresh ∧
    AtomicResponses.AtomicTable h later fresh ∧
    ExtendibleTables.Prefix k old fresh ∧
    Record h rows goalCut k columns q chosen old keyCut u v graph

theorem stageDefined (h r seedP seedS rows goalCut k columns q chosen old keyCut : M) :
    Definable₂ (Stage h r seedP seedS rows goalCut k columns q chosen old keyCut) := by
  unfold Definable₂ Stage Free.Includes le
  repeat' first
    | apply app₃ (recordDefined h rows goalCut k columns q chosen old keyCut)
    | apply app₄ (tableDefined h)
    | apply app₂ (AtomicResponses.atomicDefined h)
    | apply app₂ (ExtendibleTables.prefixDefined k)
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

theorem Stage.lower {requested smaller : M}
    (source : Stage h r seedP seedS rows goalCut k columns q chosen old keyCut graph requested)
    (below : le smaller requested) :
    Stage h r seedP seedS rows goalCut k columns q chosen old keyCut graph smaller := by
  obtain ⟨later,fresh,p,s,u,v,after,large,room,mask,keep,left,right,table,atoms,matching,record⟩ :=
    source
  exact ⟨later,fresh,p,s,u,v,le_trans below after,large,room,
    mask,keep,left,right,table,atoms,matching,record⟩

/-- The input factory is applied to actual Masks obtained from the
old atomic extension property. The resulting graph is then fixed
uniformly for arbitrarily large actual responses. -/
theorem stabilize
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h r seedP seedS) k old)
    (certificates : ∀ later p s u v : M,
      le goalCut later → Mask h later p s →
      Free.Includes seedP seedS p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      ∃ graph, Certificate h u v rows goalCut k columns q chosen old keyCut graph) :
    ∃ graph, lt graph (graphBound goalCut rows columns q keyCut) ∧
      ∀ requested,
        Stage h r seedP seedS rows goalCut k columns q chosen old keyCut graph requested := by
  have finite (requested : M) :
      ∃ graph, lt graph (graphBound goalCut rows columns q keyCut) ∧
        Stage h r seedP seedS rows goalCut k columns q chosen old keyCut graph requested := by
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
      Stage h r seedP seedS rows goalCut k columns q chosen old keyCut g b →
        Stage h r seedP seedS rows goalCut k columns q chosen old keyCut g smaller :=
    fun source => Stage.lower source below
  exact Choice.persistent
    (stageDefined h r seedP seedS rows goalCut k columns q chosen old keyCut)
    down (graphBound goalCut rows columns q keyCut) finite


/-- This is the actual cofinal response object consumed by freeze:
the fixed graph is certified by every selected later response, and
the old prefix is literally unchanged. -/
theorem stabilizeCofinal
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h r seedP seedS) k old)
    (certificates : ∀ later p s u v : M,
      le goalCut later → Mask h later p s →
      Free.Includes seedP seedS p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      ∃ graph, Certificate h u v rows goalCut k columns q chosen old keyCut graph) :
    ∃ graph, lt graph (graphBound goalCut rows columns q keyCut) ∧
      Cofinal h r seedP seedS k old rows goalCut columns q chosen keyCut graph := by
  obtain ⟨graph,small,persistent⟩ := stabilize stable certificates
  refine ⟨graph,small,?_⟩
  intro requested
  obtain ⟨later,fresh,p,s,u,v,large,above,_,source,keep,left,right,table,
    atoms,matching,record⟩ := persistent requested
  exact ⟨later,fresh,p,s,u,v,large,above,source,keep,left,right,table,
    atoms,matching,Record.certificate record⟩

#print axioms failureSourcesDefined
#print axioms recordDefined
#print axioms stageDefined
#print axioms stabilize
#print axioms stabilizeCofinal
end LTF.RULES.RankTail.FiniteRefutation
