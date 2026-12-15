import LTF.RULES.RankTailWindowLaws

/-! A false universal in the actual finite maximum has a concrete
counterrequest. A false bit is not itself a negative source: the
alternative may be a raw instantiation, self or distribution tail
which would fail if that key were raised. -/
namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF Safe Subst Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h p s plan top bound z r chosen root rootEnv : M}

def BadTail (P : M → Prop) (h plan r chosen : M) :=
  (∃ x y a d e window, Lookup plan r window ∧
    lt (pair (KeyTruth.instCode x a d) e) window ∧
    Assignment.Admissible (names h) e ∧ WF a ∧ Safe x y a ∧ Subst x y a d ∧
    Key.Graph (num 0) e (atom 4 x a) chosen ∧ ¬ Truncate.Read P d e) ∨
  (∃ i a b e window, Lookup plan r window ∧
    lt (pair (DistGeneral.code i a b) e) window ∧
    Assignment.Admissible (names h) e ∧ WF a ∧ WF b ∧ Absent i a ∧
    Key.Graph (num 0) e (atom 4 i (atom 3 a b)) chosen ∧
    Truncate.Read P a e ∧ ¬ Truncate.Read P (atom 4 i b) e) ∨
  (∃ i a e window, Lookup plan r window ∧
    lt (pair (atom 4 i a) e) window ∧
    Assignment.Admissible (names h) e ∧ WF a ∧
    Key.Graph (num 0) e (atom 4 i a) chosen ∧ ¬ Truncate.Read P a e)

/-- Literal finite own-tail satisfaction suffices to preserve this
degree's raw rules. Higher-degree rules are not claimed to survive. -/
theorem noBadPreserves (predicate : Definable P)
    (formed : WF root) (rank : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (noBad : ¬ BadTail P h plan r chosen)
    (old : MajorWindow.Valid P h plan r) :
    MajorWindow.Valid (WindowPatch.Terminal P h p plan top r chosen) h plan r := by
  apply WindowLaws.sameFinite predicate formed rank origin
  · intro x y a d e window lookup small admitted wf safe sub graph
    apply Classical.byContradiction
    intro denied
    exact noBad (.inl ⟨x,y,a,d,e,window,lookup,small,admitted,wf,safe,sub,graph,denied⟩)
  · intro i a e window lookup small admitted wf graph
    apply Classical.byContradiction
    intro denied
    exact noBad (.inr (.inr ⟨i,a,e,window,lookup,small,admitted,wf,graph,denied⟩))
  · intro i a b e window lookup small admitted wa wb absent graph
    have newPredicate :=
      WindowPatch.terminalDefined predicate h p plan top r chosen
    apply (Truncate.implication newPredicate
      (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e).mpr
    intro _
    obtain ⟨q,atDegree⟩ := KeyDegree.total (atom 4 i (atom 3 a b))
    have equal := Key.measureCoincide formed origin graph rank atDegree
    have ownRank : Degree (atom 4 i (atom 3 a b)) r := equal.symm ▸ atDegree
    apply (WindowPatch.lowerRead predicate formed rank origin
      (DistRank.consequent wa wb ownRank)).mpr
    apply (Truncate.implication predicate a (atom 4 i b) e).mpr
    intro condition
    apply Classical.byContradiction
    intro denied
    exact noBad (.inr (.inl
      ⟨i,a,b,e,window,lookup,small,admitted,wa,wb,absent,graph,condition,denied⟩))
  · exact old

/-- The actual finite maximizer produces an actual signed source
or an actual bounded raw counterrequest. No semantic negative mark
is inferred merely from a false candidate value. -/
theorem Best.falseAlternative (best : Best h p s plan top bound z)
    (formed : WF root) (rank : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (universal : Truncate.Universal chosen)
    (lower : lt r top) (small : lt chosen bound)
    (denied : ¬ Terminal z chosen) :
    Windows.Source h s plan top chosen ∨
      BadTail (Terminal z) h plan r chosen := by
  by_cases negative : Windows.Source h s plan top chosen
  · exact .inl negative
  apply Or.inr
  apply Classical.byContradiction
  intro noBad
  obtain ⟨fresh,candidate,matching⟩ :=
    best.member.windowRecode universal small negative (r := r)
  have same : Terminal fresh = WindowPatch.Terminal (Terminal z) h p plan top r chosen :=
    funext fun key => propext (matching key)
  have chosenAt : UniversalAt r chosen := ⟨universal,root,rootEnv,formed,origin,rank⟩
  apply best.noKeyImprovement candidate lower small chosenAt
  · intro q earlier
    rw [same]
    exact (WindowLaws.below (h := h) (p := p) (plan := plan) (top := top)
      (terminalDefined z) formed rank origin earlier).symm
  · intro q earlier key _ represented
    obtain ⟨_,c,e,wf,graph,degree⟩ := represented
    have low : Patch.Low r key := ⟨c,e,q,wf,graph,degree,.inl earlier⟩
    have different : key ≠ chosen := by
      intro equal
      have sameRank := Key.measureCoincide formed origin (equal ▸ graph) rank degree
      rw [← sameRank] at earlier
      exact lt_irrefl _ earlier
    constructor
    · exact fun yes => (matching key).mpr (.inl ⟨yes,.inr (.inl low)⟩)
    · intro yes
      rcases (matching key).mp yes with ⟨old,_⟩ | equal
      · exact old
      · exact (different equal).elim
  · intro old
    rw [same]
    exact noBadPreserves (terminalDefined z) formed rank origin noBad old
  · intro key _ represented yes
    obtain ⟨_,c,e,wf,graph,degree⟩ := represented
    exact (matching key).mpr
      (.inl ⟨yes,.inr (.inl ⟨c,e,r,wf,graph,degree,le_refl r⟩)⟩)
  · exact denied
  · exact (matching chosen).mpr (.inr rfl)

#print axioms noBadPreserves
#print axioms Best.falseAlternative
end LTF.RULES.RankTail.Coded
