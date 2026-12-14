import LTF.RULES.RankTailGradedProfile

/-! A real lower-rank repair of the graded candidate family. Only
unobserved universal truths with no positive seed source are removed
at the selected degree. Every retained head is read by the same actual
table, and every tail is already a strict graded observation. -/
namespace LTF.RULES.RankTail.GradedProfile
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r p s plan bottom bound z out q key c e : M}
variable {seed n start table a d u v challenge : M}

def Trim (h p plan top z q key : M) :=
  Coded.Terminal z key ∧
    (¬ Coded.UniversalAt q key ∨ Observed h plan top key ∨
      Windows.Source h p plan top key)

theorem trimDefined (h p plan top z q : M) :
    Definable (Trim h p plan top z q (M := M)) := by
  unfold Definable Trim
  exact dp_and (app₁ (Coded.terminalDefined z) (dt_var 0))
    (dp_or (dp_not (app₂ Coded.universalAtDefined (dt_const q) (dt_var 0)))
      (dp_or (app₁ (observedDefined h plan top) (dt_var 0))
        (app₁ (Windows.sourceDefined h p plan top) (dt_var 0))))

theorem trimObserved {top : M} (seen : Observed h plan top key) :
    Trim h p plan top z q key ↔ Coded.Terminal z key :=
  ⟨And.left,fun yes => ⟨yes,.inr (.inl seen)⟩⟩

theorem trimLow {top : M} (member : RankSlice.Family q c)
    (graph : Key.Graph (num 0) e c key) :
    Trim h p plan top z q key ↔ Coded.Terminal z key := by
  obtain ⟨wf,t,rank,lower⟩ := member
  have absent : ¬ Coded.UniversalAt q key := by
    rintro ⟨_,other,env,_,origin,degree⟩
    have same := Key.measureCoincide wf graph origin rank degree
    rw [same] at lower
    exact lt_irrefl _ lower
  exact ⟨And.left,fun yes => ⟨yes,.inl absent⟩⟩

theorem trimLowerRead {top : M} (member : RankBoolean.Hull q c) :
    Truncate.Read (Trim h p plan top z q) c e ↔
      Truncate.Read (Coded.Terminal z) c e := by
  obtain ⟨key,graph⟩ := Key.total e c (num 0)
  exact (Truncate.readAt graph).trans
    ((Patch.Protected.hullAgreement
      (trimDefined h p plan top z q) (Coded.terminalDefined z)
      (fun _ _ family _ origin => trimLow family origin) member graph).trans
        (Truncate.readAt graph).symm)

/-- This returns an actual member of the same finite candidate
universe, with all observed truths and the stable witness preserved. -/
theorem Candidate.trim (old : Candidate h r p s plan bottom bound z) (q : M) :
    ∃ out, Candidate h r p s plan bottom bound out ∧
      ∀ key, Coded.Terminal out key ↔ Trim h p plan (S r) z q key := by
  apply old.recode (trimDefined h p plan (S r) z q)
  · intro key ordinary
    constructor
    · exact fun yes => (Coded.terminalOrdinary ordinary).mp yes.1
    · intro atomic
      exact ⟨.inl atomic,.inl (fun represented => ordinary represented.1)⟩
  · intro key universal yes
    rcases yes.1 with atomic | ⟨_,hit⟩
    · exact (Coded.atomicNotUniversal atomic universal).elim
    · exact Coded.codeBitBelow old.1.1 hit
  · intro key source
    exact ⟨old.1.2.1 key source,.inr (.inr source)⟩
  · intro key source yes
    exact old.1.2.2 key source yes.1
  · exact fun _ seen => trimObserved seen

private theorem observedHead
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le (S r) n) (first : Lookup plan (num 0) bottom)
    (joint : GlobalFiniteTable h u v bottom table)
    (matching : FinitePrefixTests.GradedAgrees (Coded.Terminal z)
      h plan (S r) table)
    (seen : Observed h plan (S r) key)
    (formed : WF c) (typed : Assignment.Admissible (names h) e)
    (point : lt (pair c e) bottom)
    (graph : Key.Graph (num 0) e c key)
    (yes : Coded.Terminal z key) : mark table c e := by
  obtain ⟨t,window,other,env,inside,lookup,family,leaf,admitted,small,origin⟩ := seen
  have bounded := lt_of_lt_of_le small
    (built.belowFirst (le_trans (le_of_lt inside) within) lookup first)
  have trueOther : mark table other env :=
    (matching t window other env inside lookup (RankBoolean.base family)
      admitted small).mp ((Coded.readLeaf leaf origin).mpr yes)
  exact (joint.2 other env c e key bounded point
    family.1 formed admitted typed origin graph).mp trueOther

private theorem sourceHead
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le (S r) n) (first : Lookup plan (num 0) bottom)
    (keep : Free.Includes p s a d)
    (left : RankSlice.Slice a r u)
    (joint : GlobalFiniteTable h u v bottom table)
    (source : Windows.Source h p plan (S r) key)
    (formed : WF c) (degree : Degree c q) (lower : lt q r)
    (typed : Assignment.Admissible (names h) e)
    (point : lt (pair c e) bottom)
    (graph : Key.Graph (num 0) e c key) : mark table c e := by
  obtain ⟨other,env,t,window,marked,wf,admitted,rank,inside,lookup,small,origin⟩ := source
  have same := Key.measureCoincide formed graph origin degree rank
  have low : lt t r := same ▸ lower
  have bounded := lt_of_lt_of_le small
    (built.belowFirst (le_trans (le_of_lt inside) within) lookup first)
  have trueOther : mark table other env :=
    (joint.asserts admitted bounded).1
      (left.keeps ⟨wf,t,rank,low⟩ (keep.1 other env marked))
  exact (joint.2 other env c e key bounded point
    wf formed admitted typed origin graph).mp trueOther

/-- All three lower-rank rule families are true in this explicit
repair. No raw-row validity or candidate nonemptiness is assumed. -/
theorem Candidate.trimValid
    (old : Candidate h r p s plan bottom bound z)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le (S r) n) (first : Lookup plan (num 0) bottom)
    (lower : lt q r) :
    MajorWindow.Valid (Trim h p plan (S r) z q) h plan q := by
  obtain ⟨table,actual,matching⟩ := old.realized built within first
  obtain ⟨a,d,u,v,_,keep,left,_,joint⟩ := actual.1
  have predicate := trimDefined h p plan (S r) z q
  have inside : lt q (S r) := lt_trans lower (lt_succ_self r)
  have tailRead (c e window : M) (lookup : Lookup plan q window)
      (member : RankBoolean.Hull q c)
      (typed : Assignment.Admissible (names h) e)
      (point : lt (pair c e) window) :
      Truncate.Read (Trim h p plan (S r) z q) c e ↔ mark table c e :=
    (observedAgreement predicate (Coded.terminalDefined z)
      (fun _ seen => trimObserved seen) inside lookup member typed point).trans
        (matching q window c e inside lookup member typed point)
  have trueHead (i body e : M) (wf : WF body)
      (rank : Degree (atom 4 i body) q)
      (typed : Assignment.Admissible (names h) e)
      (point : lt (pair (atom 4 i body) e) bottom)
      (yes : Truncate.Read (Trim h p plan (S r) z q) (atom 4 i body) e) :
      mark table (atom 4 i body) e := by
    obtain ⟨key,graph⟩ := Key.total e (atom 4 i body) (num 0)
    obtain ⟨oldBit,kept⟩ :=
      (leafRead predicate ⟨i,body,.inr (.inr rfl)⟩ graph).mp yes
    rcases kept with absent | seen | source
    · exact (absent ⟨Truncate.universalKey graph,atom 4 i body,e,
        RawTree.wfAllIntro i wf,graph,rank⟩).elim
    · exact observedHead built within first joint matching seen
        (RawTree.wfAllIntro i wf) typed point graph oldBit
    · exact sourceHead built within first keep left joint source
        (RawTree.wfAllIntro i wf) rank lower typed point graph
  intro c e window lookup small typed
  have point := lt_of_lt_of_le small
    (built.belowFirst (le_trans (le_of_lt inside) within) lookup first)
  obtain ⟨row,family,reads⟩ := joint.1 c e typed point
  refine ⟨?_,?_,?_⟩
  · intro x y body tail shape wf safe sub rank
    subst c
    apply (Truncate.implication predicate (atom 4 x body) tail e).mpr
    intro yes
    have headSmall := lt_trans (Choice.leftSmall 3 (atom 4 x body) tail)
      (lt_succ_self (KeyTruth.instCode x body tail))
    have headPoint := MultiArchiveMax.pointSmall
      (le_of_lt (Choice.leftSmall 3 (atom 4 x body) tail)) point
    have localHead := (reads _ headSmall).mpr
      (trueHead x body e wf rank typed headPoint yes)
    have localTail := (family.1.imp (lt_succ_self _)).mp
      (family.2.1 x y body tail (lt_succ_self _) wf safe sub) localHead
    obtain ⟨t,degree⟩ := KeyDegree.total tail
    have member : RankBoolean.Hull q tail :=
      RankBoolean.base ⟨RawTree.substWF wf sub,t,degree,
        KeyDegree.substitutedBelow wf safe sub rank degree⟩
    have tailSmall := lt_trans (Choice.rightSmall 3 (atom 4 x body) tail)
      (lt_succ_self (KeyTruth.instCode x body tail))
    have tailPoint := MultiArchiveMax.pointSmall
      (le_of_lt (Choice.rightSmall 3 (atom 4 x body) tail)) small
    exact (tailRead tail e window lookup member typed tailPoint).mpr
      ((reads tail tailSmall).mp localTail)
  · intro i a b shape wa wb fresh rank
    subst c
    apply (Truncate.implication predicate
      (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e).mpr
    intro yes
    have headSmall := lt_trans
      (Choice.leftSmall 3 (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)))
      (lt_succ_self (DistGeneral.code i a b))
    have headPoint := MultiArchiveMax.pointSmall
      (le_of_lt
        (Choice.leftSmall 3 (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)))) point
    have localHead := (reads _ headSmall).mpr
      (trueHead i (atom 3 a b) e (RawTree.wfImpIntro wa wb) rank typed headPoint yes)
    have localTail := (family.1.imp (lt_succ_self _)).mp
      (family.2.2.1 i a b wa wb fresh (lt_succ_self _)) localHead
    have tailSmall := lt_trans
      (Choice.rightSmall 3 (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)))
      (lt_succ_self (DistGeneral.code i a b))
    have tailPoint := MultiArchiveMax.pointSmall
      (le_of_lt
        (Choice.rightSmall 3 (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)))) small
    exact (tailRead _ e window lookup (DistRank.consequent wa wb rank)
      typed tailPoint).mpr ((reads _ tailSmall).mp localTail)
  · intro i body shape wf rank yes
    subst c
    have localHead := (reads _ (lt_succ_self _)).mpr
      (trueHead i body e wf rank typed point yes)
    have localBody := family.2.2.2.2.1 i body wf (lt_succ_self _) localHead
    obtain ⟨t,degree⟩ := KeyDegree.total body
    have member : RankBoolean.Hull q body :=
      RankBoolean.base ⟨wf,t,degree,KeyDegree.forallBody wf rank degree⟩
    have bodySmall := lt_trans (Choice.rightSmall 4 i body)
      (lt_succ_self (atom 4 i body))
    have bodyPoint := MultiArchiveMax.pointSmall
      (le_of_lt (Choice.rightSmall 4 i body)) small
    exact (tailRead body e window lookup member typed bodyPoint).mpr
      ((reads body bodySmall).mp localBody)

/-- Rule validity is the first observation of the row. The repair
keeps every earlier degree and may discard unobserved truths only
at the current degree, so the actual maximum must already be valid. -/
theorem Best.lowerValid
    (best : Best h r p s plan bottom bound z)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le (S r) n) (first : Lookup plan (num 0) bottom)
    (lower : lt q r) :
    MajorWindow.Valid (Coded.Terminal z) h plan q := by
  obtain ⟨out,candidate,reads⟩ := Candidate.trim best.1 q
  have same : Coded.Terminal out = Trim h p plan (S r) z q :=
    funext fun key => propext (reads key)
  have repaired : MajorWindow.Valid (Coded.Terminal out) h plan q := by
    rw [same]
    exact Candidate.trimValid best.1 built within first lower
  have earlierRules (j : M) (earlier : lt j q) :
      MajorWindow.Valid (Coded.Terminal out) h plan j ↔
        MajorWindow.Valid (Coded.Terminal z) h plan j := by
    rw [same]
    exact windowBelow (fun _ _ member => trimLowerRead member) earlier
  have earlierKeys (j key : M) (earlier : lt j q)
      (represented : Coded.UniversalAt j key) :
      Coded.Terminal out key ↔ Coded.Terminal z key := by
    rw [same]
    obtain ⟨_,c,e,wf,graph,rank⟩ := represented
    exact trimLow ⟨wf,j,rank,earlier⟩ graph
  apply Coded.observationRules.mp
  apply best.2 out candidate q (num 0)
    (lt_trans lower (lt_succ_self r)) (zero_lt_succ bound)
  · intro j col earlier _
    simp only [Coded.observationAtPair]
    constructor
    · rintro (⟨zero,valid⟩ | ⟨key,column,degree,truth⟩)
      · exact .inl ⟨zero,(earlierRules j earlier).mpr valid⟩
      · exact .inr ⟨key,column,degree,(earlierKeys j key earlier degree).mpr truth⟩
    · rintro (⟨zero,valid⟩ | ⟨key,column,degree,truth⟩)
      · exact .inl ⟨zero,(earlierRules j earlier).mp valid⟩
      · exact .inr ⟨key,column,degree,(earlierKeys j key earlier degree).mp truth⟩
  · intro col impossible
    exact (not_lt_zero col impossible).elim
  · exact Coded.observationRules.mpr repaired

#print axioms Candidate.trim
#print axioms Candidate.trimValid
#print axioms Best.lowerValid
end LTF.RULES.RankTail.GradedProfile
