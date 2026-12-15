import LTF.RULES.RankTailLowPinnedReading
import LTF.RULES.RankTailWindowObstruction

/-! A first high failure of the low-pinned maximum must be attached
to an actual positive source. Clear only the non-source universals
at or above that degree, recode inside the same finite candidate
universe, and use the maximum's rule-priority observation. No true
unmarked universal is silently promoted to a source. -/
namespace LTF.RULES.RankTail.LowPinned
open LTF.A.Model LTF.H6
open Diagonal (atom)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h p s plan top bound floor initial z out q key c e i a : M}

def Clear (P : M → Prop) (h p plan top q key : M) :=
  Truncate.Terminal P q key ∨ (P key ∧ Windows.Source h p plan top key)

theorem clearDefined (predicate : Definable P) (h p plan top q : M) :
    Definable (Clear P h p plan top q) := by
  unfold Definable Clear
  exact dp_or (app₁ (Truncate.terminalDefined predicate q) (dt_var 0))
    (dp_and (app₁ predicate (dt_var 0))
      (app₁ (Windows.sourceDefined h p plan top) (dt_var 0)))

theorem clearOld (yes : Clear P h p plan top q key) : P key :=
  yes.elim (fun hit => hit.1) (fun hit => hit.1)

theorem clearLow (low : Truncate.Low q key) :
    Clear P h p plan top q key ↔ P key :=
  ⟨clearOld,fun old => .inl ⟨old,.inr low⟩⟩

theorem clearLowerRead (predicate : Definable P) (member : RankBoolean.Hull q c) :
    Read (Clear P h p plan top q) c e ↔ Read P c e := by
  obtain ⟨key,graph⟩ := Key.total e c (num 0)
  have same : BooleanValue.Truth (Clear P h p plan top q) key ↔
      BooleanValue.Truth P key := by
    apply Patch.Protected.hullAgreement
      (clearDefined predicate h p plan top q) predicate _ member graph
    intro code output family leaf reading
    obtain ⟨wf,r,rank,small⟩ := family
    exact clearLow ⟨code,e,r,wf,reading,rank,small⟩
  exact (Patch.readAt graph).trans (same.trans (Patch.readAt graph).symm)

theorem clearHeadSource (predicate : Definable P)
    (formed : WF a) (rank : Degree (atom 4 i a) q)
    (graph : Key.Graph (num 0) e (atom 4 i a) key)
    (yes : Read (Clear P h p plan top q) (atom 4 i a) e) :
    Windows.Source h p plan top key := by
  have leaf := Key.leaf graph ⟨i,a,.inr (.inr rfl)⟩
  have hit : Clear P h p plan top q key :=
    (BooleanValue.truthLeaf (clearDefined predicate h p plan top q) leaf).mp
      ((Patch.readAt graph).mp yes)
  rcases hit with ⟨_,ordinary | low⟩ | ⟨_,source⟩
  · exact (ordinary (Truncate.universalKey graph)).elim
  · exact (lt_irrefl q
      ((Truncate.lowAt (RawTree.wfAllIntro i formed) graph rank).mp low)).elim
  · exact source

theorem clearRecode (candidate : Coded.Candidate h p s plan top bound z) (q : M) :
    ∃ fresh, Coded.Candidate h p s plan top bound fresh ∧
      ∀ key, Coded.Terminal fresh key ↔ Clear (Coded.Terminal z) h p plan top q key := by
  apply Coded.recode (h := h) (p := p) (s := s)
    (plan := plan) (top := top) (bound := bound)
    (clearDefined (Coded.terminalDefined z) h p plan top q)
  · intro key ordinary
    constructor
    · exact fun yes => (Coded.terminalOrdinary ordinary).mp (clearOld yes)
    · exact fun atomic => .inl ⟨(Coded.terminalOrdinary ordinary).mpr atomic,.inl ordinary⟩
  · intro key universal yes
    rcases clearOld yes with atomic | ⟨_,hit⟩
    · exact (Coded.atomicNotUniversal atomic universal).elim
    · exact Coded.codeBitBelow candidate.1 hit
  · exact fun key source => .inr ⟨candidate.2.1 key source,source⟩
  · exact fun key source yes => candidate.2.2 key source (clearOld yes)

theorem clearPins
    (matching : ∀ key, Coded.Terminal out key ↔
      Clear (Coded.Terminal z) h p plan top q key)
    (above : lt floor q) : Pins floor z out := by
  intro key low
  obtain ⟨c,e,r,wf,graph,rank,room⟩ := low
  exact (matching key).trans
    (clearLow ⟨c,e,r,wf,graph,rank,lt_of_le_of_lt room above⟩)

def SourceBad (P : M → Prop) (h p plan top q : M) :=
  ∃ key, Coded.UniversalAt q key ∧ Windows.Source h p plan top key ∧
    Coded.BadTail P h plan q key

/-- With no real source counterrequest at this rank, the concrete
clearing satisfies every actual raw row at the rank. -/
theorem clearValid (predicate : Definable P)
    (noBad : ¬ SourceBad P h p plan top q) :
    MajorWindow.Valid (Clear P h p plan top q) h plan q := by
  have absent {i a env key : M}
      (wf : WF a) (rank : Degree (atom 4 i a) q)
      (graph : Key.Graph (num 0) env (atom 4 i a) key)
      (yes : Read (Clear P h p plan top q) (atom 4 i a) env) :
      ¬ Coded.BadTail P h plan q key := by
    intro bad
    exact noBad ⟨key,
      ⟨Truncate.universalKey graph,atom 4 i a,env,RawTree.wfAllIntro i wf,graph,rank⟩,
      clearHeadSource predicate wf rank graph yes,bad⟩
  intro code env window lookup small typed
  refine ⟨?_,?_,?_⟩
  · intro x y a d shape wf safe sub rank
    subst code
    apply (Patch.implication (clearDefined predicate h p plan top q) (atom 4 x a) d env).mpr
    intro yes
    obtain ⟨key,graph⟩ := Key.total env (atom 4 x a) (num 0)
    have law : FiniteCut.Clause (atom 4 x a) d := .inl ⟨x,y,a,rfl,wf,safe,sub⟩
    apply (clearLowerRead predicate (law.lower rank)).mpr
    apply Classical.byContradiction
    intro denied
    exact absent wf rank graph yes
      (.inl ⟨x,y,a,d,env,window,lookup,small,typed,wf,safe,sub,graph,denied⟩)
  · intro i a b shape wa wb fresh rank
    subst code
    apply (Patch.implication (clearDefined predicate h p plan top q)
      (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env).mpr
    intro yes
    obtain ⟨key,graph⟩ := Key.total env (atom 4 i (atom 3 a b)) (num 0)
    have law : FiniteCut.Clause (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) :=
      .inr (.inl ⟨i,a,b,rfl,rfl,wa,wb,fresh⟩)
    apply (clearLowerRead predicate (law.lower rank)).mpr
    apply (Patch.implication predicate a (atom 4 i b) env).mpr
    intro condition
    apply Classical.byContradiction
    intro denied
    exact absent (RawTree.wfImpIntro wa wb) rank graph yes
      (.inr (.inl ⟨i,a,b,env,window,lookup,small,typed,wa,wb,fresh,graph,condition,denied⟩))
  · intro i a shape wf rank yes
    subst code
    obtain ⟨key,graph⟩ := Key.total env (atom 4 i a) (num 0)
    have law : FiniteCut.Clause (atom 4 i a) a := .inr (.inr ⟨i,a,rfl,rfl,wf⟩)
    apply (clearLowerRead predicate (law.lower rank)).mpr
    apply Classical.byContradiction
    intro denied
    exact absent wf rank graph yes
      (.inr (.inr ⟨i,a,env,window,lookup,small,typed,wf,graph,denied⟩))

/-- This conclusion concerns an actual positive source in the
original candidate, not a merely true key selected by the maximum. -/
theorem Best.sourceBad
    (best : Best h p s plan top bound floor initial z)
    (above : lt floor q) (lower : lt q top)
    (failed : ¬ MajorWindow.Valid (Coded.Terminal z) h plan q) :
    SourceBad (Coded.Terminal z) h p plan top q := by
  apply Classical.byContradiction
  intro noBad
  obtain ⟨fresh,candidate,matching⟩ := clearRecode best.member q
  have pinned : Pins floor initial fresh := by
    intro key low
    exact ((clearPins matching above) key low).trans (best.pins key low)
  have actual : Candidate h p s plan top bound floor initial fresh :=
    ⟨candidate,pinned⟩
  have equal : Coded.Terminal fresh = Clear (Coded.Terminal z) h p plan top q :=
    funext fun key => propext (matching key)
  have valid : MajorWindow.Valid (Coded.Terminal fresh) h plan q := by
    rw [equal]
    exact clearValid (Coded.terminalDefined z) noBad
  apply FinitePreference.Ranked.noRepair best actual lower (zero_lt_succ bound)
  · intro r col below small
    exact ((clearPins matching below).observation
      (h := h) (plan := plan) (col := col) (le_refl r)).symm
  · intro col below
    exact (not_lt_zero col below).elim
  · exact fun yes => failed (Coded.observationRules.mp yes)
  · exact Coded.observationRules.mpr valid

theorem Best.sourceBadAtFirst
    (best : Best h p s plan top bound floor initial z)
    (first : LocalObstruction.Window.First (Coded.Terminal z) h plan top)
    (above : lt floor first.degree) :
    SourceBad (Coded.Terminal z) h p plan top first.degree :=
  best.sourceBad above first.below
    (LocalObstruction.Window.invalidAt (Coded.terminalDefined z)
      first.failed first.admitted first.atWindow first.point)

#print axioms clearLowerRead
#print axioms clearRecode
#print axioms clearValid
#print axioms Best.sourceBad
#print axioms Best.sourceBadAtFirst
end LTF.RULES.RankTail.LowPinned
