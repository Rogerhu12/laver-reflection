import LTF.RULES.EnvironmentJoint

/-! A single actual upper assignment for an internally finite set of
source assignments. The whole low-code family is handled at once:
whenever all requested sources agree on a formula's free variables,
the constructed target agrees with every one of them. -/
namespace LTF.RULES.EnvironmentFinite
open LTF.A.Model LTF.H6
open Assignment (Admissible)
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h request cut k e f g c : M}

private def Seen (request k e : M) := lt e k ∧ bit request e

private def Pairwise (request k c : M) :=
  ∀ e f, Seen request k e → Seen request k f → DistAgreement.Agree c e f

private def Stage (h request cut k g : M) :=
  Admissible (names h) g ∧
    (∀ e, Seen request k e → EnvironmentOrder.Relation cut e g) ∧
    ∀ c, WF c → lt c cut → Pairwise request k c →
      ∀ e, Seen request k e → DistAgreement.Agree c e g

private theorem seenDefined (request : M) : Definable₂ (Seen request) := by
  unfold Definable₂ Seen
  exact dp_and (dp_lt (dt_var 1) (dt_var 0))
    (dp_bit (dt_const request) (dt_var 1))

private theorem pairwiseDefined (request : M) : Definable₂ (Pairwise request) := by
  unfold Definable₂ Pairwise
  apply dp_all
  apply dp_all
  exact dp_imp (app₂ (seenDefined request) (dt_var 2) (dt_var 1))
    (dp_imp (app₂ (seenDefined request) (dt_var 2) (dt_var 0))
      (app₃ AgreementSigns.agreeDefined (dt_var 3) (dt_var 1) (dt_var 0)))

private theorem stageDefined (h request cut : M) : Definable₂ (Stage h request cut) := by
  unfold Definable₂ Stage
  apply dp_and
  · exact SelfInner.admittedDef (dt_const h) (dt_var 1)
  apply dp_and
  · apply dp_all
    exact dp_imp (app₂ (seenDefined request) (dt_var 1) (dt_var 0))
      (app₃ EnvironmentOrder.relationDefined (dt_const cut) (dt_var 0) (dt_var 2))
  · apply dp_all
    apply dp_imp
    · exact app₁ NormImages.wfDefined (dt_var 0)
    apply dp_imp
    · exact dp_lt (dt_var 0) (dt_const cut)
    apply dp_imp
    · exact app₂ (pairwiseDefined request) (dt_var 1) (dt_var 0)
    apply dp_all
    exact dp_imp (app₂ (seenDefined request) (dt_var 2) (dt_var 0))
      (app₃ AgreementSigns.agreeDefined (dt_var 1) (dt_var 0) (dt_var 3))

private theorem seenStep (seen : Seen request k e) : Seen request (S k) e :=
  ⟨lt_trans seen.1 (lt_succ_self k),seen.2⟩

private theorem pairwiseLower (same : Pairwise request (S k) c) : Pairwise request k c :=
  fun _ _ left right => same _ _ (seenStep left) (seenStep right)

private theorem selfRelation (typed : Admissible (names h) e) :
    EnvironmentOrder.Relation cut e e := by
  refine ⟨EnvironmentOrder.admitted typed,?_,
    fun _ _ read => .inr (.inl read),le_refl _⟩
  intro i x y first second
  rw [Diagonal.unique first second]
  exact le_refl _

private theorem extendStage
    (typed : ∀ e, bit request e → Admissible (names h) e)
    (previous : Stage h request cut k g) :
    ∃ f, Stage h request cut (S k) f := by
  by_cases needed : bit request k
  · by_cases existing : ∃ e, Seen request k e
    · obtain ⟨base,seen⟩ := existing
      obtain ⟨f,typedF,left,right,common⟩ :=
        EnvironmentJoint.common previous.1 (typed k needed) cut
      refine ⟨f,typedF,?_,?_⟩
      · intro e member
        rcases lt_succ.mp member.1 with earlier | eq
        · exact (previous.2.1 e ⟨earlier,member.2⟩).trans left
        · subst e
          exact right
      · intro c formed low pairwise e member
        have old := previous.2.2 c formed low (pairwiseLower pairwise)
        have bridge : DistAgreement.Agree c g k :=
          (old base seen).symm.trans
            (pairwise base k (seenStep seen) ⟨lt_succ_self k,needed⟩)
        have join := common c formed low bridge
        rcases lt_succ.mp member.1 with earlier | eq
        · exact (old e ⟨earlier,member.2⟩).trans join.1
        · subst e
          exact join.2
    · refine ⟨k,typed k needed,?_,?_⟩
      · intro e member
        rcases lt_succ.mp member.1 with earlier | eq
        · exact (existing ⟨e,earlier,member.2⟩).elim
        · subst e
          exact selfRelation (typed k needed)
      · intro c _ _ _ e member
        rcases lt_succ.mp member.1 with earlier | eq
        · exact (existing ⟨e,earlier,member.2⟩).elim
        · subst e
          exact fun _ _ _ => Iff.rfl
  · refine ⟨g,previous.1,?_,?_⟩
    · intro e member
      rcases lt_succ.mp member.1 with earlier | eq
      · exact previous.2.1 e ⟨earlier,member.2⟩
      · subst e
        exact (needed member.2).elim
    · intro c formed low pairwise e member
      rcases lt_succ.mp member.1 with earlier | eq
      · exact previous.2.2 c formed low (pairwiseLower pairwise) e ⟨earlier,member.2⟩
      · subst e
        exact (needed member.2).elim

/-- The request is an actual PA bit code of environments. Its size
and the formula cutoff may both be nonstandard. -/
theorem common (h request cut : M)
    (typed : ∀ e, bit request e → Admissible (names h) e) :
    ∃ g, Admissible (names h) g ∧
      (∀ e, bit request e → EnvironmentOrder.Relation cut e g) ∧
      ∀ c, WF c → lt c cut →
        (∀ e f, bit request e → bit request f → DistAgreement.Agree c e f) →
        ∀ e, bit request e → DistAgreement.Agree c e g := by
  let P := fun k => ∃ g, Stage h request cut k g
  have defined : Definable P := by
    unfold Definable P
    apply dp_ex
    exact app₂ (stageDefined h request cut) (dt_var 1) (dt_var 0)
  have build : P request := by
    apply induction_on request defined
    · refine ⟨num 0,Assignment.admissibleNil (Assignment.defaultDomain h),?_,?_⟩
      · intro e seen
        exact (not_lt_zero e seen.1).elim
      · intro _ _ _ _ e seen
        exact (not_lt_zero e seen.1).elim
    · intro k previous
      obtain ⟨g,stage⟩ := previous
      exact extendStage typed stage
  obtain ⟨g,stage⟩ := build
  refine ⟨g,stage.1,fun e hit => stage.2.1 e ⟨Names.bit_lt hit,hit⟩,?_⟩
  intro c formed low same e hit
  exact stage.2.2 c formed low
    (fun a b left right => same a b left.2 right.2)
    e ⟨Names.bit_lt hit,hit⟩

#print axioms common
end LTF.RULES.EnvironmentFinite
