import LTF.RULES.RankTailGradedRepair

/-! A single unobserved universal key can be raised inside the
same actual graded-profile family. Its lower readings do not change.
Thus a false unobserved key in the real finite maximum has an actual
negative source or a raw bad tail. Observed false keys remain separate. -/
namespace LTF.RULES.RankTail.GradedProfile
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h r p s plan bottom bound z out q key c e root rootEnv chosen : M}

def Raise (P : M → Prop) (chosen key : M) := P key ∨ key = chosen

theorem raiseDefined (predicate : Definable P) (chosen : M) :
    Definable (Raise P chosen) := by
  unfold Definable Raise
  exact dp_or (app₁ predicate (dt_var 0)) (dp_eq (dt_var 0) (dt_const chosen))

theorem raiseHead (predicate : Definable P) {i body : M}
    (graph : Key.Graph (num 0) e (atom 4 i body) key) :
    Truncate.Read (Raise P chosen) (atom 4 i body) e ↔
      Truncate.Read P (atom 4 i body) e ∨ key = chosen :=
  (leafRead (raiseDefined predicate chosen) ⟨i,body,.inr (.inr rfl)⟩ graph).trans
    (or_congr (leafRead predicate ⟨i,body,.inr (.inr rfl)⟩ graph).symm Iff.rfl)

theorem raiseLow
    (formed : WF root) (rank : Degree root q)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (member : RankSlice.Family q c)
    (graph : Key.Graph (num 0) e c key) :
    Raise P chosen key ↔ P key := by
  obtain ⟨_,t,degree,lower⟩ := member
  have different : key ≠ chosen := by
    intro equal
    have same := Key.measureCoincide formed origin (equal ▸ graph) rank degree
    rw [← same] at lower
    exact lt_irrefl _ lower
  exact ⟨fun yes => yes.elim id (fun equal => (different equal).elim),Or.inl⟩

theorem raiseLowerRead (predicate : Definable P)
    (formed : WF root) (rank : Degree root q)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (member : RankBoolean.Hull q c) :
    Truncate.Read (Raise P chosen) c e ↔ Truncate.Read P c e := by
  obtain ⟨key,graph⟩ := Key.total e c (num 0)
  exact (Truncate.readAt graph).trans
    ((Patch.Protected.hullAgreement (raiseDefined predicate chosen) predicate
      (fun _ _ family _ actual => raiseLow formed rank origin family actual)
        member graph).trans (Truncate.readAt graph).symm)

/-- The stable table is unchanged, rather than independently
reselected after the new key is set. -/
theorem Candidate.raise (old : Candidate h r p s plan bottom bound z)
    (universal : Truncate.Universal chosen) (small : lt chosen bound)
    (safe : ¬ Windows.Source h s plan (S r) chosen)
    (unseen : ¬ Observed h plan (S r) chosen) :
    ∃ out, Candidate h r p s plan bottom bound out ∧
      ∀ key, Coded.Terminal out key ↔ Raise (Coded.Terminal z) chosen key := by
  apply old.recode (raiseDefined (Coded.terminalDefined z) chosen)
  · intro key ordinary
    constructor
    · rintro (before | equal)
      · exact (Coded.terminalOrdinary ordinary).mp before
      · exact (ordinary (equal.symm ▸ universal)).elim
    · exact fun atomic => .inl (.inl atomic)
  · intro key atUniversal yes
    rcases yes with oldBit | equal
    · rcases oldBit with atomic | ⟨_,hit⟩
      · exact (Coded.atomicNotUniversal atomic atUniversal).elim
      · exact Coded.codeBitBelow old.1.1 hit
    · exact equal.symm ▸ small
  · exact fun key source => .inl (old.1.2.1 key source)
  · intro key source yes
    rcases yes with oldBit | equal
    · exact old.1.2.2 key source oldBit
    · exact safe (equal ▸ source)
  · intro key seen
    constructor
    · rintro (before | equal)
      · exact before
      · exact (unseen (equal ▸ seen)).elim
    · exact Or.inl

theorem raiseNoBad (predicate : Definable P)
    (formed : WF root) (rank : Degree root q)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (noBad : ¬ Coded.BadTail P h plan q chosen)
    (old : MajorWindow.Valid P h plan q) :
    MajorWindow.Valid (Raise P chosen) h plan q := by
  have newPredicate := raiseDefined predicate chosen
  have lowerRead (c e : M) (member : RankBoolean.Hull q c) :
      Truncate.Read (Raise P chosen) c e ↔ Truncate.Read P c e :=
    raiseLowerRead predicate formed rank origin member
  intro c e window lookup small typed
  have before := old c e window lookup small typed
  refine ⟨?_,?_,?_⟩
  · intro x y a d shape wf safe sub degree
    subst c
    apply (Truncate.implication newPredicate (atom 4 x a) d e).mpr
    intro yes
    obtain ⟨key,graph⟩ := Key.total e (atom 4 x a) (num 0)
    obtain ⟨t,targetRank⟩ := KeyDegree.total d
    have target : RankBoolean.Hull q d :=
      RankBoolean.base ⟨RawTree.substWF wf sub,t,targetRank,
        KeyDegree.substitutedBelow wf safe sub degree targetRank⟩
    apply (lowerRead d e target).mpr
    rcases (raiseHead predicate graph).mp yes with previous | equal
    · exact (Truncate.implication predicate (atom 4 x a) d e).mp
        (before.1 x y a d rfl wf safe sub degree) previous
    · apply Classical.byContradiction
      intro denied
      exact noBad (.inl
        ⟨x,y,a,d,e,window,lookup,small,typed,wf,safe,sub,equal ▸ graph,denied⟩)
  · intro i a b shape wa wb fresh degree
    subst c
    apply (Truncate.implication newPredicate
      (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e).mpr
    intro yes
    obtain ⟨key,graph⟩ := Key.total e (atom 4 i (atom 3 a b)) (num 0)
    apply (lowerRead _ e (DistRank.consequent wa wb degree)).mpr
    rcases (raiseHead predicate graph).mp yes with previous | equal
    · exact (Truncate.implication predicate
        (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e).mp
        (before.2.1 i a b rfl wa wb fresh degree) previous
    · apply (Truncate.implication predicate a (atom 4 i b) e).mpr
      intro condition
      apply Classical.byContradiction
      intro denied
      exact noBad (.inr (.inl
        ⟨i,a,b,e,window,lookup,small,typed,wa,wb,fresh,equal ▸ graph,condition,denied⟩))
  · intro i a shape wf degree yes
    subst c
    obtain ⟨key,graph⟩ := Key.total e (atom 4 i a) (num 0)
    obtain ⟨t,bodyRank⟩ := KeyDegree.total a
    have member : RankBoolean.Hull q a :=
      RankBoolean.base ⟨wf,t,bodyRank,KeyDegree.forallBody wf degree bodyRank⟩
    apply (lowerRead a e member).mpr
    rcases (raiseHead predicate graph).mp yes with previous | equal
    · exact before.2.2 i a rfl wf degree previous
    · apply Classical.byContradiction
      intro denied
      exact noBad (.inr (.inr
        ⟨i,a,e,window,lookup,small,typed,wf,equal ▸ graph,denied⟩))

/-- This is a maximum in the proved inhabited graded family. The
ordinary unrestricted Coded maximum is not substituted for it. -/
theorem Best.falseAlternativeOfUnobserved
    (best : Best h r p s plan bottom bound z)
    (formed : WF root) (rank : Degree root q)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (universal : Truncate.Universal chosen)
    (inside : lt q (S r)) (small : lt chosen bound)
    (unseen : ¬ Observed h plan (S r) chosen)
    (denied : ¬ Coded.Terminal z chosen) :
    Windows.Source h s plan (S r) chosen ∨
      Coded.BadTail (Coded.Terminal z) h plan q chosen := by
  by_cases negative : Windows.Source h s plan (S r) chosen
  · exact .inl negative
  apply Or.inr
  apply Classical.byContradiction
  intro noBad
  obtain ⟨out,candidate,reads⟩ :=
    Candidate.raise best.1 universal small negative unseen
  have same : Coded.Terminal out = Raise (Coded.Terminal z) chosen :=
    funext fun key => propext (reads key)
  have earlierRules (j : M) (earlier : lt j q) :
      MajorWindow.Valid (Coded.Terminal out) h plan j ↔
        MajorWindow.Valid (Coded.Terminal z) h plan j := by
    rw [same]
    exact windowBelow
      (fun _ _ member => raiseLowerRead (Coded.terminalDefined z)
        formed rank origin member) earlier
  have earlierKeys (j key : M) (earlier : lt j q)
      (represented : Coded.UniversalAt j key) :
      Coded.Terminal out key ↔ Coded.Terminal z key := by
    rw [same]
    obtain ⟨_,c,e,wf,graph,degree⟩ := represented
    exact raiseLow formed rank origin ⟨wf,j,degree,earlier⟩ graph
  have keepRules (old : MajorWindow.Valid (Coded.Terminal z) h plan q) :
      MajorWindow.Valid (Coded.Terminal out) h plan q := by
    rw [same]
    exact raiseNoBad (Coded.terminalDefined z) formed rank origin noBad old
  have agreement := FinitePreference.Ranked.monotoneRow
    (Coded.observationDefined h plan) best candidate inside (by
      intro j col earlier _
      simp only [Coded.observationAtPair]
      constructor
      · rintro (⟨zero,valid⟩ | ⟨key,column,degree,truth⟩)
        · exact .inl ⟨zero,(earlierRules j earlier).mpr valid⟩
        · exact .inr ⟨key,column,degree,(earlierKeys j key earlier degree).mpr truth⟩
      · rintro (⟨zero,valid⟩ | ⟨key,column,degree,truth⟩)
        · exact .inl ⟨zero,(earlierRules j earlier).mp valid⟩
        · exact .inr ⟨key,column,degree,(earlierKeys j key earlier degree).mp truth⟩) (by
      intro col _ yes
      apply Coded.observationAtPair.mpr
      rcases Coded.observationAtPair.mp yes with
        ⟨zero,valid⟩ | ⟨key,column,degree,truth⟩
      · exact .inl ⟨zero,keepRules valid⟩
      · exact .inr ⟨key,column,degree,(reads key).mpr (.inl truth)⟩)
  have fresh : Coded.Terminal out chosen := (reads chosen).mpr (.inr rfl)
  have atDegree : Coded.UniversalAt q chosen :=
    ⟨universal,root,rootEnv,formed,origin,rank⟩
  have yes := (agreement (S chosen) (succ_lt_succ small)).mpr
    (Coded.observationKey.mpr ⟨atDegree,fresh⟩)
  exact denied (Coded.observationKey.mp yes).2

theorem Best.falseAlternative
    (best : Best h r p s plan bottom bound z)
    (formed : WF root) (rank : Degree root q)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (universal : Truncate.Universal chosen)
    (inside : lt q (S r)) (small : lt chosen bound)
    (denied : ¬ Coded.Terminal z chosen) :
    Observed h plan (S r) chosen ∨
      Windows.Source h s plan (S r) chosen ∨
        Coded.BadTail (Coded.Terminal z) h plan q chosen := by
  by_cases seen : Observed h plan (S r) chosen
  · exact .inl seen
  · exact .inr (best.falseAlternativeOfUnobserved formed rank origin
      universal inside small seen denied)

#print axioms Candidate.raise
#print axioms raiseNoBad
#print axioms Best.falseAlternativeOfUnobserved
#print axioms Best.falseAlternative
end LTF.RULES.RankTail.GradedProfile
