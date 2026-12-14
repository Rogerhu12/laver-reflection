import LTF.RULES.RankTailFinitePrefixTests
import LTF.RULES.RankTailFalseAlternative

/-! Actual stable lower profiles for the fixed original seed.
The candidate code keeps every strict-rank observation of one actual
atomic response table. Only keys outside that lower family are filled
from the positive seed. The finite choice below is deliberately a
restricted maximum; it is not identified with Coded.Best. -/
namespace LTF.RULES.RankTail.SeedProfile
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r p s plan n start bottom bound z code table key c e : M}
variable {seed a d u v challenge : M}

private theorem sourceMono
    (keep : ∀ c e, mark p c e → mark a c e)
    (origin : Windows.Source h p plan (S r) key) :
    Windows.Source h a plan (S r) key := by
  obtain ⟨c,e,q,w,hit,wf,typed,rank,low,lookup,small,graph⟩ := origin
  exact ⟨c,e,q,w,keep c e hit,wf,typed,rank,low,lookup,small,graph⟩

private theorem sourceClip
    (slice : RankSlice.Slice a (S r) u)
    (keep : ∀ c e, mark p c e → mark a c e)
    (origin : Windows.Source h p plan (S r) key) :
    Windows.Source h u plan (S r) key := by
  obtain ⟨c,e,q,w,hit,wf,typed,rank,low,lookup,small,graph⟩ := origin
  exact ⟨c,e,q,w,slice.keeps ⟨wf,q,rank,low⟩ (keep c e hit),
    wf,typed,rank,low,lookup,small,graph⟩

/-- Both signs concern the fixed seed, not a later response's code.
Only the source's own stated degree is used when clipping the actual
response; unrelated higher seed markers need not be discarded. -/
theorem seedSeparation
    (live : Live h p s)
    (lowerJoint : ∀ q, lt q (S r) → Joint h q)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le (S r) n) (first : Lookup plan (num 0) bottom) :
    ∀ key, Windows.Source h p plan (S r) key →
      Windows.Source h s plan (S r) key → False := by
  obtain ⟨b,_,ready⟩ :=
    Windows.prepareSeparation lowerJoint bottom (num 0)
  obtain ⟨a,d,actual,keep⟩ := live b
  obtain ⟨u,left⟩ := RankSlice.clip a (S r)
  obtain ⟨v,right⟩ := RankSlice.clip d (S r)
  have apart := ready u v (actual.clip left right) (RankPersistent.closed left right)
  intro key yes no
  exact apart.windowSources built within first
    (sourceClip left keep.1 yes) (sourceClip right keep.2 no)

def Profile (h r bottom z table : M) :=
  ∀ c e, RankBoolean.Hull r c → Assignment.Admissible (names h) e →
    lt (pair c e) bottom →
      (Truncate.Read (Coded.Terminal z) c e ↔ mark table c e)

theorem profileDefined (h r bottom : M) :
    Definable₂ (Profile h r bottom (M := M)) := by
  unfold Definable₂ Profile
  repeat' first
    | apply app₁ (RankBoolean.defined r)
    | apply SelfInner.admittedDef
    | apply app₃ Coded.readUniform
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_iff
    | apply dp_imp
    | apply dp_all

private def Blend (h p plan r code key : M) :=
  (Coded.Terminal code key ∧
    (¬ Truncate.Universal key ∨ Truncate.Low r key)) ∨
  (Truncate.Universal key ∧ ¬ Truncate.Low r key ∧
    Windows.Source h p plan (S r) key)

private theorem blendDefined (h p plan r code : M) :
    Definable (Blend h p plan r code (M := M)) := by
  unfold Definable Blend
  exact dp_or
    (dp_and (app₁ (Coded.terminalDefined code) (dt_var 0))
      (dp_or (dp_not (app₁ Truncate.universalDefined (dt_var 0)))
        (app₂ Truncate.lowDefined (dt_const r) (dt_var 0))))
    (dp_and (app₁ Truncate.universalDefined (dt_var 0))
      (dp_and (dp_not (app₂ Truncate.lowDefined (dt_const r) (dt_var 0)))
        (app₁ (Windows.sourceDefined h p plan (S r)) (dt_var 0))))

private theorem blendOrdinary (ordinary : ¬ Truncate.Universal key) :
    Blend h p plan r code key ↔ Coded.AtomicTruth key := by
  constructor
  · rintro (⟨old,_⟩ | ⟨universal,_,_⟩)
    · exact old.elim id (fun yes => (ordinary yes.1).elim)
    · exact (ordinary universal).elim
  · exact fun yes => .inl ⟨.inl yes,.inl ordinary⟩

private theorem blendLow
    (family : RankSlice.Family r c)
    (graph : Key.Graph (num 0) e c key) :
    Blend h p plan r code key ↔ Coded.Terminal code key := by
  obtain ⟨wf,q,rank,small⟩ := family
  have low := (Truncate.lowAt wf graph rank).mpr small
  constructor
  · rintro (⟨old,_⟩ | ⟨_,high,_⟩)
    · exact old
    · exact (high low).elim
  · exact fun yes => .inl ⟨yes,.inr low⟩

private theorem blendRead (member : RankBoolean.Hull r c) :
    Truncate.Read (Blend h p plan r code) c e ↔
      Truncate.Read (Coded.Terminal code) c e := by
  obtain ⟨key,graph⟩ := Key.total e c (num 0)
  exact (Truncate.readAt graph).trans
    ((Patch.Protected.hullAgreement (blendDefined h p plan r code)
      (Coded.terminalDefined code)
      (fun _ _ family _ graph => blendLow family graph) member graph).trans
      (Truncate.readAt graph).symm)

private theorem ordinaryPositive
    (live : Live h p s) (origin : Windows.Source h p plan (S r) key)
    (ordinary : ¬ Truncate.Universal key) : Coded.AtomicTruth key := by
  obtain ⟨a,d,mask,keep⟩ := live (num 0)
  exact Coded.positiveAtomic mask (sourceMono keep.1 origin) ordinary

private theorem ordinaryNegative
    (live : Live h p s) (origin : Windows.Source h s plan (S r) key) :
    ¬ Coded.AtomicTruth key := by
  obtain ⟨a,d,mask,keep⟩ := live (num 0)
  exact Coded.negativeAtomic mask (sourceMono keep.2 origin)

/-- Lift exactly one actual lower response to a full signed coded
candidate. The table, atom interpretation and all lower readings stay
unchanged. Higher seed keys are separated by the proved lower IH. -/
theorem assemble
    (live : Live h p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le (S r) n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (apart : ∀ key, Windows.Source h p plan (S r) key →
      Windows.Source h s plan (S r) key → False)
    (actual : AtomicResponses.Family h r p s bottom table) :
    ∃ z, Coded.Candidate h p s plan (S r) bound z ∧
      Profile h r bottom z table := by
  obtain ⟨a,d,u,v,mask,keep,left,right,joint⟩ := actual.1
  obtain ⟨code,_,bits,matching⟩ :=
    Coded.encodeAtBound keys joint actual.2.tableAtoms
  have sourceBound (support key : M)
      (origin : Windows.Source h support plan (S r) key) : lt key bound := by
    obtain ⟨c,e,_,point,graph⟩ := Windows.bounded built within first origin
    exact keys c e key point graph
  have lowPositive (key : M) (origin : Windows.Source h p plan (S r) key)
      (low : Truncate.Low r key) : Coded.Terminal code key := by
    obtain ⟨c,e,q,w,hit,wf,typed,rank,small,atWindow,point,graph⟩ := origin
    have lower := (Truncate.lowAt wf graph rank).mp low
    have bounded := lt_of_lt_of_le point
      (built.belowFirst (le_trans (le_of_lt small) within) atWindow first)
    have positive := (joint.asserts typed bounded).1
      (left.keeps ⟨wf,q,rank,lower⟩ (keep.1 c e hit))
    exact (Coded.readLeaf (live.leaf (.inl hit)) graph).mp
      ((matching c e wf typed bounded).mpr positive)
  have lowNegative (key : M) (origin : Windows.Source h s plan (S r) key)
      (low : Truncate.Low r key) : ¬ Coded.Terminal code key := by
    obtain ⟨c,e,q,w,hit,wf,typed,rank,small,atWindow,point,graph⟩ := origin
    have lower := (Truncate.lowAt wf graph rank).mp low
    have bounded := lt_of_lt_of_le point
      (built.belowFirst (le_trans (le_of_lt small) within) atWindow first)
    have negative := (joint.asserts typed bounded).2
      (right.keeps ⟨wf,q,rank,lower⟩ (keep.2 c e hit))
    intro yes
    exact negative ((matching c e wf typed bounded).mp
      ((Coded.readLeaf (live.leaf (.inr hit)) graph).mpr yes))
  obtain ⟨z,candidate,exactBits⟩ := Coded.recode (h := h) (p := p) (s := s) (plan := plan)
    (top := S r) (bound := bound) (blendDefined h p plan r code)
    (fun _ ordinary => blendOrdinary ordinary) (by
      intro key universal yes
      rcases yes with ⟨old,_⟩ | ⟨_,_,origin⟩
      · rcases old with atomic | ⟨_,hit⟩
        · exact (Coded.atomicNotUniversal atomic universal).elim
        · obtain ⟨i,a,e,point,_,_,graph,_⟩ := (bits key).mp hit
          exact keys _ _ _ point graph
      · exact sourceBound p key origin) (by
      intro key origin
      by_cases ordinary : ¬ Truncate.Universal key
      · exact .inl ⟨.inl (ordinaryPositive (r := r) (plan := plan) live origin ordinary),.inl ordinary⟩
      · have universal : Truncate.Universal key := Classical.not_not.mp ordinary
        by_cases low : Truncate.Low r key
        · exact .inl ⟨lowPositive key origin low,.inr low⟩
        · exact .inr ⟨universal,low,origin⟩) (by
      intro key origin yes
      rcases yes with ⟨old,ordinary | low⟩ | ⟨_,_,positive⟩
      · exact ordinaryNegative (r := r) (plan := plan) live origin
          (old.elim id (fun yes => (ordinary yes.1).elim))
      · exact lowNegative key origin low old
      · exact apart key positive origin)
  have same : Coded.Terminal z = Blend h p plan r code :=
    funext fun key => propext (exactBits key)
  refine ⟨z,candidate,?_⟩
  intro c e member typed small
  rw [same]
  exact (blendRead member).trans
    (matching c e (RankBoolean.formed member) typed small)

def Candidate (h r p s plan bottom bound z : M) :=
  Coded.Candidate h p s plan (S r) bound z ∧
  ∃ table, ExtendibleTables.Extendible
    (AtomicResponses.Family h r p s) bottom table ∧
    Profile h r bottom z table

theorem candidateDefined (h r p s plan bottom bound : M) :
    Definable (Candidate h r p s plan bottom bound (M := M)) := by
  unfold Definable Candidate
  apply dp_and (app₁ (Coded.candidateDefined h p s plan (S r) bound) (dt_var 0))
  apply dp_ex
  exact dp_and
    (app₂ (ExtendibleTables.defined (AtomicResponses.familyDefined h r p s))
      (dt_const bottom) (dt_var 0))
    (app₂ (profileDefined h r bottom) (dt_var 1) (dt_var 0))

/-- Genuine nonemptiness. The fixed finite seed and lower Joint
hypotheses provide the actual mask responses, stable table and signed
separation; none of these is assumed as a new candidate axiom. -/
theorem inhabited
    (live : Live h p s)
    (lowerJoint : ∀ q, lt q (S r) → Joint h q) (large : le (num 16) r)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le (S r) n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound) :
    ∃ z, Candidate h r p s plan bottom bound z := by
  have apart := seedSeparation live lowerJoint built within first
  obtain ⟨table,actual,stable⟩ :=
    AtomicResponses.complete live (lowerJoint r (lt_succ_self r)) large bottom
  obtain ⟨z,candidate,profile⟩ := assemble live built within first keys apart actual
  exact ⟨z,candidate,table,stable,profile⟩

/-- This is the strict version of GradedAgrees: q < S r gives
q ≤ r, and never asks the lower table to read a rank-r parent head. -/
theorem Profile.graded
    (profile : Profile h r bottom z table)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le (S r) n) (first : Lookup plan (num 0) bottom) :
    FinitePrefixTests.GradedAgrees (Coded.Terminal z) h plan (S r) table := by
  intro q window c e lower lookup member typed small
  exact profile c e (RankBoolean.mono member (lt_succ.mp lower)) typed
    (lt_of_lt_of_le small
      (built.belowFirst (le_trans (le_of_lt lower) within) lookup first))

/-- Raising at the slicing boundary is a real repair of this same
finite candidate family: the exact stable witness table is retained.
No corresponding claim is made for a lower-rank patch. -/
theorem Candidate.patchAtTop {root rootEnv chosen : M}
    (old : Candidate h r p s plan bottom bound z)
    (formed : WF root) (rank : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (universal : Truncate.Universal chosen) (small : lt chosen bound)
    (negative : ¬ Windows.Source h s plan (S r) chosen) :
    ∃ fresh, Candidate h r p s plan bottom bound fresh ∧
      ∀ key, Coded.Terminal fresh key ↔
        WindowPatch.Terminal (Coded.Terminal z) h p plan (S r) r chosen key := by
  obtain ⟨fresh,candidate,reads⟩ := old.1.windowRecode universal small negative (r := r)
  obtain ⟨table,stable,profile⟩ := old.2
  have same : Coded.Terminal fresh =
      WindowPatch.Terminal (Coded.Terminal z) h p plan (S r) r chosen :=
    funext fun key => propext (reads key)
  refine ⟨fresh,⟨candidate,table,stable,?_⟩,reads⟩
  intro c e member typed point
  rw [same]
  exact (WindowPatch.lowerRead (Coded.terminalDefined z) formed rank origin member).trans
    (profile c e member typed point)

def Best (h r p s plan bottom bound z : M) :=
  FinitePreference.Ranked (Candidate h r p s plan bottom bound)
    (Coded.Observation h plan) (S bound) (S r) z

theorem choose (member : Candidate h r p s plan bottom bound z) :
    ∃ out, Best h r p s plan bottom bound out :=
  FinitePreference.maximizeRanked
    (candidateDefined h r p s plan bottom bound)
    (Coded.observationDefined h plan) ⟨z,member⟩ (S bound) (S r)

/-- Only the boundary-degree alternative is claimed. Its proof uses
the actual patchAtTop witness, so the finite maximum stays inside the
same inhabited stable-profile family throughout the comparison. -/
theorem Best.falseAlternativeAtTop {root rootEnv chosen : M}
    (best : Best h r p s plan bottom bound z)
    (formed : WF root) (rank : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (universal : Truncate.Universal chosen) (small : lt chosen bound)
    (denied : ¬ Coded.Terminal z chosen) :
    Windows.Source h s plan (S r) chosen ∨
      Coded.BadTail (Coded.Terminal z) h plan r chosen := by
  by_cases negative : Windows.Source h s plan (S r) chosen
  · exact .inl negative
  apply Or.inr
  apply Classical.byContradiction
  intro noBad
  obtain ⟨out,candidate,reads⟩ :=
    Candidate.patchAtTop best.1 formed rank origin universal small negative
  have same : Coded.Terminal out =
      WindowPatch.Terminal (Coded.Terminal z) h p plan (S r) r chosen :=
    funext fun key => propext (reads key)
  have earlierRules (q : M) (lower : lt q r) :
      MajorWindow.Valid (Coded.Terminal out) h plan q ↔
        MajorWindow.Valid (Coded.Terminal z) h plan q := by
    rw [same]
    exact WindowLaws.below (Coded.terminalDefined z) formed rank origin lower
  have earlierKeys (q key : M) (lower : lt q r)
      (represented : Coded.UniversalAt q key) :
      Coded.Terminal out key ↔ Coded.Terminal z key := by
    obtain ⟨_,c,e,wf,graph,degree⟩ := represented
    have low : Patch.Low r key := ⟨c,e,q,wf,graph,degree,le_of_lt lower⟩
    have different : key ≠ chosen := by
      intro equal
      have ranks := Key.measureCoincide formed origin (equal ▸ graph) rank degree
      rw [← ranks] at lower
      exact lt_irrefl _ lower
    constructor
    · intro yes
      rcases (reads key).mp yes with ⟨old,_⟩ | equal
      · exact old
      · exact (different equal).elim
    · exact fun yes => (reads key).mpr (.inl ⟨yes,.inr (.inl low)⟩)
  have keepRules (old : MajorWindow.Valid (Coded.Terminal z) h plan r) :
      MajorWindow.Valid (Coded.Terminal out) h plan r := by
    rw [same]
    exact Coded.noBadPreserves (Coded.terminalDefined z) formed rank origin noBad old
  have keepKeys (key : M) (represented : Coded.UniversalAt r key)
      (yes : Coded.Terminal z key) : Coded.Terminal out key := by
    obtain ⟨_,c,e,wf,graph,degree⟩ := represented
    exact (reads key).mpr
      (.inl ⟨yes,.inr (.inl ⟨c,e,r,wf,graph,degree,le_refl r⟩)⟩)
  have agreement := FinitePreference.Ranked.monotoneRow
    (Coded.observationDefined h plan) best candidate (lt_succ_self r) (by
      intro q col lower _
      simp only [Coded.observationAtPair]
      constructor
      · rintro (⟨zero,valid⟩ | ⟨key,column,degree,truth⟩)
        · exact .inl ⟨zero,(earlierRules q lower).mpr valid⟩
        · exact .inr ⟨key,column,degree,(earlierKeys q key lower degree).mpr truth⟩
      · rintro (⟨zero,valid⟩ | ⟨key,column,degree,truth⟩)
        · exact .inl ⟨zero,(earlierRules q lower).mp valid⟩
        · exact .inr ⟨key,column,degree,(earlierKeys q key lower degree).mp truth⟩) (by
      intro col _ yes
      apply Coded.observationAtPair.mpr
      rcases Coded.observationAtPair.mp yes with
        ⟨zero,valid⟩ | ⟨key,column,degree,truth⟩
      · exact .inl ⟨zero,keepRules valid⟩
      · exact .inr ⟨key,column,degree,keepKeys key degree truth⟩)
  have fresh : Coded.Terminal out chosen := (reads chosen).mpr (.inr rfl)
  have atDegree : Coded.UniversalAt r chosen :=
    ⟨universal,root,rootEnv,formed,origin,rank⟩
  have observed := (agreement (S chosen) (succ_lt_succ small)).mpr
    (Coded.observationKey.mpr ⟨atDegree,fresh⟩)
  exact denied (Coded.observationKey.mp observed).2

#print axioms seedSeparation
#print axioms assemble
#print axioms inhabited
#print axioms Candidate.patchAtTop
#print axioms choose
#print axioms Best.falseAlternativeAtTop
end LTF.RULES.RankTail.SeedProfile
