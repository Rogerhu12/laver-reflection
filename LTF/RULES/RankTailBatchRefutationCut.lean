import LTF.RULES.RankTailRefutationCut
import LTF.RULES.RankTailGapBatch

/-! Simultaneous repair against the unchanged finite refutation.
Every raised key has the original critical degree. The original
chosen key and all original priority comparisons stay fixed. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open ResponsePrefixes (Valued Visible)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h p s rows cut k columns q chosen old keyCut graph root rootEnv z fresh r batch : M}

theorem checkedBatch (predicate : Definable P)
    (ranked : BatchPatch.AtRank q batch)
    (valid : FiniteCut.Valid rows)
    (before : ∀ head tail env, FiniteCut.At rows head tail env →
      Assignment.Admissible (names h) env →
      (Truncate.Read P head env → Truncate.Read P tail env))
    (own : ∀ key, bit batch key →
      ∀ head tail env, FiniteCut.At rows head tail env →
        Assignment.Admissible (names h) env →
        Key.Graph (num 0) env head key → Truncate.Read P tail env) :
    ∀ head tail env, FiniteCut.At rows head tail env →
      Assignment.Admissible (names h) env →
      (Truncate.Read (PlainBatch.Terminal P q batch) head env →
        Truncate.Read (PlainBatch.Terminal P q batch) tail env) := by
  intro head tail env row typed
  exact GapBatch.clause predicate ranked (valid head tail env row)
    (before head tail env row typed)
    (fun key added origin => own key added head tail env row typed origin)

private theorem emptySource {plan top key : M} :
    ¬ Windows.Source h (num 0) plan top key := by
  rintro ⟨c,e,degree,window,marked,_,_,_,_,_,_,_⟩
  exact not_lt_zero _ (Names.bit_lt marked)

theorem recodeBatch (bounded : lt z (pow (num 2) keyCut))
    (ranked : BatchPatch.AtRank q batch)
    (within : ∀ key, bit batch key → lt key keyCut) :
    ∃ fresh, lt fresh (pow (num 2) keyCut) ∧
      ∀ key, Coded.Terminal fresh key ↔
        PlainBatch.Terminal (Coded.Terminal z) q batch key := by
  have predicate := PlainBatch.terminalDefined (Coded.terminalDefined z) q batch
  have ordinary (key : M) (outside : ¬ Truncate.Universal key) :
      PlainBatch.Terminal (Coded.Terminal z) q batch key ↔ Coded.AtomicTruth key := by
    constructor
    · rintro (⟨yes,_⟩ | added)
      · exact (Coded.terminalOrdinary outside).mp yes
      · exact (outside (ranked key added).1).elim
    · exact fun atomic => .inl ⟨.inl atomic,.inl outside⟩
  have inside (key : M) (universal : Truncate.Universal key)
      (yes : PlainBatch.Terminal (Coded.Terminal z) q batch key) : lt key keyCut := by
    rcases yes with ⟨atomic | ⟨_,hit⟩,_⟩ | added
    · exact (Coded.atomicNotUniversal atomic universal).elim
    · exact Coded.codeBitBelow bounded hit
    · exact within key added
  obtain ⟨fresh,candidate,matching⟩ := Coded.recode
    (h := num 0) (p := num 0) (s := num 0) (plan := num 0) (top := num 0)
    predicate ordinary inside
    (fun _ source => (emptySource source).elim)
    (fun _ source => (emptySource source).elim)
  exact ⟨fresh,candidate.1,matching⟩

theorem batchRaiseBits
    (ranked : BatchPatch.AtRank q batch)
    (chosenIn : bit batch chosen)
    (reading : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) k →
      (mark old c e ↔ Truncate.Read (Coded.Terminal z) c e))
    (matching : ∀ key, Coded.Terminal fresh key ↔
      PlainBatch.Terminal (Coded.Terminal z) q batch key) :
    RaiseBits h k columns q chosen old fresh := by
  have oldValue {a b : M} (atDegree : Coded.UniversalAt a b) :
      Valued h k old b ↔ Visible h k b ∧ Coded.Terminal z b :=
    ResponsePrefixes.valuedReading (Coded.terminalDefined z) atDegree.1 reading
  have newValue {b : M} (universal : Truncate.Universal b) :
      bit fresh b ↔ PlainBatch.Terminal (Coded.Terminal z) q batch b :=
    (terminalUniversal universal).symm.trans (matching b)
  refine ⟨?_,?_,(newValue (ranked chosen chosenIn).1).mpr (.inr chosenIn)⟩
  · intro a b lower small atDegree
    obtain ⟨c,e,wf,other,atRank⟩ := atDegree.2
    have excluded : ¬ bit batch b := by
      intro added
      obtain ⟨root,env,formed,origin,degree⟩ := (ranked b added).2
      have ranks := Key.measureCoincide formed origin other degree atRank
      rw [← ranks] at lower
      exact lt_irrefl _ lower
    have low : Patch.Low q b :=
      (Patch.lowAt wf other atRank).mpr (.inl lower)
    have same : PlainBatch.Terminal (Coded.Terminal z) q batch b ↔
        Coded.Terminal z b := by
      constructor
      · rintro (⟨yes,_⟩ | added)
        · exact yes
        · exact (excluded added).elim
      · exact fun yes => .inl ⟨yes,.inr low⟩
    exact (oldValue atDegree).trans
      (and_congr Iff.rfl (same.symm.trans (newValue atDegree.1).symm))
  · intro b small atDegree before
    obtain ⟨visible,yes⟩ := (oldValue atDegree).mp before
    obtain ⟨c,e,wf,other,atRank⟩ := atDegree.2
    have low : Patch.Low q b := (Patch.lowAt wf other atRank).mpr (le_refl q)
    exact (newValue atDegree.1).mpr (.inl ⟨yes,.inr low⟩)

/-- All seven failure classes are checked against the same graph.
Batch repair leaves only an actual higher positive source used by
that graph; no new priority or certificate is selected. -/
theorem Certificate.batchHigherPositive
    (certificate : Certificate h p s rows cut k columns q chosen old keyCut graph)
    (persistent : RankedLive h r p s)
    (bounded : lt z (pow (num 2) keyCut))
    (ranked : BatchPatch.AtRank q batch)
    (chosenIn : bit batch chosen)
    (within : ∀ key, bit batch key → lt key keyCut)
    (valid : FiniteCut.Valid rows)
    (signs : Signs h p s cut z)
    (checked : Checked h rows z)
    (reading : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) k →
      (mark old c e ↔ Truncate.Read (Coded.Terminal z) c e))
    (own : ∀ key, bit batch key →
      ∀ head tail env, FiniteCut.At rows head tail env →
        Assignment.Admissible (names h) env →
        Key.Graph (num 0) env head key →
        Truncate.Read (Coded.Terminal z) tail env)
    (negative : ∀ key, bit batch key →
      ∀ c e, mark s c e → ¬ Key.Graph (num 0) e c key) :
    ∃ c e i body rank,
      lt (pair c e) cut ∧ Assignment.Admissible (names h) e ∧
      mark p c e ∧ Used 0 graph c e ∧ c = atom 4 i body ∧
      Degree c rank ∧ lt q rank ∧ lt rank r := by
  obtain ⟨fresh,small,matching⟩ := recodeBatch bounded ranked within
  have predicateEqual : Coded.Terminal fresh =
      PlainBatch.Terminal (Coded.Terminal z) q batch :=
    funext fun key => propext (matching key)
  have newChecked : Checked h rows fresh := by
    unfold Checked
    rw [predicateEqual]
    exact checkedBatch (Coded.terminalDefined z) ranked valid checked own
  have raised : RaiseBits h k columns q chosen old fresh :=
    batchRaiseBits ranked chosenIn reading matching
  obtain ⟨index,hit⟩ := certificate.total fresh small
  have failure := (certificate.sound hit).2.2

  rcases failure with
    ⟨c,e,equal,point,typed,marked,denied⟩ |
    ⟨c,e,equal,point,typed,marked,yes⟩ |
    ⟨head,tail,env,equal,row,typed,yes,denied⟩ |
    ⟨a,b,equal,lower,point,atDegree,before,denied⟩ |
    ⟨a,b,equal,lower,point,atDegree,visible,denied,yes⟩ |
    ⟨b,equal,point,atDegree,before,denied⟩ |
    ⟨equal,denied⟩
  · have wf := persistent.live.formed (.inl marked)
    have leaf := persistent.live.leaf (.inl marked)
    have before := (signs c e typed point).1 marked
    have lost : ¬ Truncate.Read
        (PlainBatch.Terminal (Coded.Terminal z) q batch) c e := by
      rw [← predicateEqual]
      exact denied
    obtain ⟨i,body,rank,shape,atRank,higher⟩ :=
      PlainBatch.positiveLoss (Coded.terminalDefined z) ranked wf leaf before lost
    obtain ⟨_,upper,atUpper,inside⟩ := persistent.closed c e (.inl marked)
    have rankEqual := KeyDegree.unique atRank atUpper
    have rankSmall : lt rank r := by
      rw [rankEqual]
      exact inside
    have used : Used 0 graph c e := ⟨fresh,by simpa only [equal] using hit⟩
    exact ⟨c,e,i,body,rank,point,typed,marked,used,shape,atRank,higher,rankSmall⟩
  · have wf := persistent.live.formed (.inr marked)
    have leaf := persistent.live.leaf (.inr marked)
    have denied := (signs c e typed point).2 marked
    have gained : Truncate.Read (PlainBatch.Terminal (Coded.Terminal z) q batch) c e := by
      rw [← predicateEqual]
      exact yes
    obtain ⟨key,origin,added⟩ :=
      PlainBatch.negativeGain (Coded.terminalDefined z) leaf denied gained
    exact (negative key added c e marked origin).elim
  · exact (denied (newChecked head tail env row typed yes)).elim
  · exact (denied ((raised.1 a b lower point atDegree).mp before).2).elim
  · exact (denied ((raised.1 a b lower point atDegree).mpr ⟨visible,yes⟩)).elim
  · exact (denied (raised.2.1 b point atDegree before)).elim
  · exact (denied raised.2.2).elim

#print axioms checkedBatch
#print axioms recodeBatch
#print axioms batchRaiseBits
#print axioms Certificate.batchHigherPositive
end LTF.RULES.RankTail.FiniteRefutation
