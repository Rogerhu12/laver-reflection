import LTF.RULES.RankTailRefutationSources

/-! A first genuine cut in the fixed finite refutation. Once all own
consequents of one raised key are true in the same old reading, the
ordinary one-key cofactor satisfies every checked row. The remaining
failure must name a fixed higher positive source in the graph. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open ResponsePrefixes (Valued Visible)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h p s rows cut k columns q chosen old keyCut graph root rootEnv z fresh r : M}

theorem checkedPatch (predicate : Definable P)
    (formed : WF root) (degree : Degree root q)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (valid : FiniteCut.Valid rows)
    (before : ∀ head tail env, FiniteCut.At rows head tail env →
      Assignment.Admissible (names h) env →
      (Truncate.Read P head env → Truncate.Read P tail env))
    (own : ∀ head tail env, FiniteCut.At rows head tail env →
      Assignment.Admissible (names h) env →
      Key.Graph (num 0) env head chosen → Truncate.Read P tail env) :
    ∀ head tail env, FiniteCut.At rows head tail env →
      Assignment.Admissible (names h) env →
      (Truncate.Read (Patch.Terminal P q chosen) head env →
        Truncate.Read (Patch.Terminal P q chosen) tail env) := by
  intro head tail env row typed yes
  have law := valid head tail env row
  obtain ⟨i,a,equal,wf⟩ := law.universalHead
  subst head
  obtain ⟨key,headKey⟩ := Key.total env (atom 4 i a) (num 0)
  obtain ⟨rank,headRank⟩ := KeyDegree.total (atom 4 i a)
  rcases (Patch.head predicate wf headKey headRank).mp yes with ⟨previous,low⟩ | same
  · have lower := RankBoolean.mono (law.lower headRank) low
    exact (Patch.lowerRead predicate formed degree origin lower).mpr
      (before _ _ _ row typed previous)
  · have chosenKey : Key.Graph (num 0) env (atom 4 i a) chosen := same ▸ headKey
    have ranks := Key.measureCoincide formed origin chosenKey degree headRank
    have low : le rank q := by rw [← ranks]; exact le_refl q
    have lower := RankBoolean.mono (law.lower headRank) low
    exact (Patch.lowerRead predicate formed degree origin lower).mpr
      (own _ _ _ row typed chosenKey)

private theorem emptySource {plan top key : M} :
    ¬ Windows.Source h (num 0) plan top key := by
  rintro ⟨c,e,degree,window,marked,_,_,_,_,_,_,_⟩
  exact not_lt_zero _ (Names.bit_lt marked)

theorem recodePatch (bounded : lt z (pow (num 2) keyCut))
    (selected : Truncate.Universal chosen) (small : lt chosen keyCut) :
    ∃ fresh, lt fresh (pow (num 2) keyCut) ∧
      ∀ key, Coded.Terminal fresh key ↔ Patch.Terminal (Coded.Terminal z) q chosen key := by
  have predicate := Patch.terminalDefined (Coded.terminalDefined z) q chosen
  have ordinary (key : M) (outside : ¬ Truncate.Universal key) :
      Patch.Terminal (Coded.Terminal z) q chosen key ↔ Coded.AtomicTruth key := by
    constructor
    · rintro (⟨yes,_⟩ | equal)
      · exact (Coded.terminalOrdinary outside).mp yes
      · exact (outside (equal.symm ▸ selected)).elim
    · exact fun atomic => .inl ⟨.inl atomic,.inl outside⟩
  have within (key : M) (universal : Truncate.Universal key)
      (yes : Patch.Terminal (Coded.Terminal z) q chosen key) : lt key keyCut := by
    rcases yes with ⟨atomic | ⟨_,hit⟩,_⟩ | equal
    · exact (Coded.atomicNotUniversal atomic universal).elim
    · exact Coded.codeBitBelow bounded hit
    · simpa only [equal] using small
  obtain ⟨fresh,candidate,matching⟩ := Coded.recode
    (h := num 0) (p := num 0) (s := num 0) (plan := num 0) (top := num 0)
    predicate ordinary within
    (fun _ source => (emptySource source).elim)
    (fun _ source => (emptySource source).elim)
  exact ⟨fresh,candidate.1,matching⟩

theorem terminalUniversal {code key : M} (universal : Truncate.Universal key) :
    Coded.Terminal code key ↔ bit code key := by
  constructor
  · rintro (atomic | ⟨_,hit⟩)
    · exact (Coded.atomicNotUniversal atomic universal).elim
    · exact hit
  · exact fun hit => .inr ⟨universal,hit⟩

theorem patchRaiseBits
    (formed : WF root) (degree : Degree root q)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (selected : Truncate.Universal chosen)
    (reading : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) k →
      (mark old c e ↔ Truncate.Read (Coded.Terminal z) c e))
    (matching : ∀ key, Coded.Terminal fresh key ↔
      Patch.Terminal (Coded.Terminal z) q chosen key) :
    RaiseBits h k columns q chosen old fresh := by
  have oldValue {a b : M} (atDegree : Coded.UniversalAt a b) :
      Valued h k old b ↔ Visible h k b ∧ Coded.Terminal z b :=
    ResponsePrefixes.valuedReading (Coded.terminalDefined z) atDegree.1 reading
  have newValue {b : M} (universal : Truncate.Universal b) :
      bit fresh b ↔ Patch.Terminal (Coded.Terminal z) q chosen b :=
    (terminalUniversal universal).symm.trans (matching b)
  refine ⟨?_,?_,(newValue selected).mpr (.inr rfl)⟩
  · intro a b lower small atDegree
    obtain ⟨c,e,wf,other,atRank⟩ := atDegree.2
    have different : b ≠ chosen := by
      intro equal
      have ranks := Key.measureCoincide formed origin (equal ▸ other) degree atRank
      rw [← ranks] at lower
      exact lt_irrefl _ lower
    have low : Patch.Low q b :=
      (Patch.lowAt wf other atRank).mpr (.inl lower)
    have same : Patch.Terminal (Coded.Terminal z) q chosen b ↔
        Coded.Terminal z b := by
      constructor
      · rintro (⟨yes,_⟩ | equal)
        · exact yes
        · exact (different equal).elim
      · exact fun yes => .inl ⟨yes,.inr low⟩
    exact (oldValue atDegree).trans
      (and_congr Iff.rfl (same.symm.trans (newValue atDegree.1).symm))
  · intro b small atDegree before
    obtain ⟨visible,yes⟩ := (oldValue atDegree).mp before
    obtain ⟨c,e,wf,other,atRank⟩ := atDegree.2
    have low : Patch.Low q b := (Patch.lowAt wf other atRank).mpr (le_refl q)
    exact (newValue atDegree.1).mpr (.inl ⟨yes,.inr low⟩)

/-- After the actual own-row premises are discharged, a fixed
refutation names a genuine higher positive source in that graph. -/
theorem Certificate.higherPositive
    (certificate : Certificate h p s rows cut k columns q chosen old keyCut graph)
    (persistent : RankedLive h r p s)
    (bounded : lt z (pow (num 2) keyCut))
    (formed : WF root) (degree : Degree root q)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (selected : Truncate.Universal chosen) (chosenSmall : lt chosen keyCut)
    (valid : FiniteCut.Valid rows)
    (signs : Signs h p s cut z)
    (checked : Checked h rows z)
    (reading : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) k →
      (mark old c e ↔ Truncate.Read (Coded.Terminal z) c e))
    (own : ∀ head tail env, FiniteCut.At rows head tail env →
      Assignment.Admissible (names h) env →
      Key.Graph (num 0) env head chosen →
      Truncate.Read (Coded.Terminal z) tail env)
    (negative : ∀ c e, mark s c e →
      ¬ Key.Graph (num 0) e c chosen) :
    ∃ c e i body rank,
      lt (pair c e) cut ∧ Assignment.Admissible (names h) e ∧
      mark p c e ∧ Used 0 graph c e ∧ c = atom 4 i body ∧
      Degree c rank ∧ lt q rank ∧ lt rank r := by
  obtain ⟨fresh,small,matching⟩ := recodePatch (q := q) bounded selected chosenSmall
  have predicateEqual : Coded.Terminal fresh =
      Patch.Terminal (Coded.Terminal z) q chosen :=
    funext fun key => propext (matching key)
  have newChecked : Checked h rows fresh := by
    unfold Checked
    rw [predicateEqual]
    exact checkedPatch (Coded.terminalDefined z) formed degree origin valid checked own
  have raised : RaiseBits h k columns q chosen old fresh :=
    patchRaiseBits formed degree origin selected reading matching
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
        (Patch.Terminal (Coded.Terminal z) q chosen) c e := by
      rw [← predicateEqual]
      exact denied
    obtain ⟨i,body,rank,shape,atRank,higher⟩ :=
      Patch.positiveLoss (Coded.terminalDefined z) selected wf leaf before lost
    obtain ⟨_,upper,atUpper,inside⟩ := persistent.closed c e (.inl marked)
    obtain ⟨key,sourceKey⟩ := Key.total e c (num 0)
    have rankEqual := Key.measureCoincide wf sourceKey sourceKey atRank atUpper
    have rankSmall : lt rank r := by
      rw [rankEqual]
      exact inside
    have used : Used 0 graph c e := ⟨fresh,by simpa only [equal] using hit⟩
    exact ⟨c,e,i,body,rank,point,typed,marked,used,shape,atRank,higher,rankSmall⟩
  · have wf := persistent.live.formed (.inr marked)
    have leaf := persistent.live.leaf (.inr marked)
    have denied := (signs c e typed point).2 marked
    have gained : Truncate.Read (Patch.Terminal (Coded.Terminal z) q chosen) c e := by
      rw [← predicateEqual]
      exact yes
    exact (negative c e marked
      (Patch.negativeGain (Coded.terminalDefined z) selected wf leaf denied gained)).elim
  · exact (denied (newChecked head tail env row typed yes)).elim
  · exact (denied ((raised.1 a b lower point atDegree).mp before).2).elim
  · exact (denied ((raised.1 a b lower point atDegree).mpr ⟨visible,yes⟩)).elim
  · exact (denied (raised.2.1 b point atDegree before)).elim
  · exact (denied raised.2.2).elim

#print axioms checkedPatch
#print axioms recodePatch
#print axioms patchRaiseBits
#print axioms Certificate.higherPositive
end LTF.RULES.RankTail.FiniteRefutation
