import LTF.RULES.EnvironmentJoint
import LTF.RULES.AgreementLive

/-! Two independently persistent supports have one actual target
environment and one persistent image pair. The same pair carries all
their agreeing formulas below the internal cutoff. -/
namespace LTF.RULES.AgreementCommon
open LTF.A.Model LTF.H6
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s u v e f : M}

/-- The proposition parameter belongs to the forcing interface.
No predicate on model elements is introduced by quantifying over it. -/
theorem common
    (left : Stable.Live (names h) (chart selector) p s)
    (right : Stable.Live (names h) (chart selector) u v)
    (typedE : Assignment.Admissible (names h) e)
    (typedF : Assignment.Admissible (names h) f) (cut : M) :
    ∃ g q r, Assignment.Admissible (names h) g ∧
      Stable.Live (names h) (chart selector) q r ∧
      ∀ c, WF c → lt c cut → DistAgreement.Agree c e f →
        (∀ P : Prop, Free.Forces p s c e P → Free.Forces q r c g P) ∧
        (∀ P : Prop, Free.Forces u v c f P → Free.Forces q r c g P) := by
  obtain ⟨g,typed,first,second,agree⟩ := EnvironmentJoint.common typedE typedF cut
  obtain ⟨a,b,merged,keepLeft,keepRight⟩ := left.merge right
  obtain ⟨q,r,pos,neg,target⟩ := AgreementLive.batch merged cut g
  refine ⟨g,q,r,typed,target,?_⟩
  intro c formed small same
  have both := agree c formed small same
  exact ⟨fun P forced =>
      AgreementLive.forces merged pos neg formed small first both.1
        (forced.mono keepLeft),
    fun P forced =>
      AgreementLive.forces merged pos neg formed small second both.2
        (forced.mono keepRight)⟩

/-- One actual code-prefix table retains every agreeing forced
consequence of both source supports. There is no union of independently
chosen Boolean tables. -/
theorem table
    (left : Stable.Live (names h) (chart selector) p s)
    (right : Stable.Live (names h) (chart selector) u v)
    (typedE : Assignment.Admissible (names h) e)
    (typedF : Assignment.Admissible (names h) f) (cut : M) :
    ∃ g q r t, Assignment.Admissible (names h) g ∧
      Stable.Live (names h) (chart selector) q r ∧
      Free.Compatible q r cut g t ∧
      ∀ c, WF c → lt c cut → DistAgreement.Agree c e f →
        (∀ P : Prop, Free.Forces p s c e P → (bit t c ↔ P)) ∧
        (∀ P : Prop, Free.Forces u v c f P → (bit t c ↔ P)) := by
  obtain ⟨g,q,r,typed,target,carry⟩ := common left right typedE typedF cut
  obtain ⟨t,complete⟩ := target.complete cut g
  exact ⟨g,q,r,t,typed,target,complete,fun c formed small same =>
    ⟨fun P forced => (carry c formed small same).1 P forced t (complete.atCode small),
     fun P forced => (carry c formed small same).2 P forced t (complete.atCode small)⟩⟩

theorem certificate
    (left : Stable.Live (names h) (chart selector) p s)
    (right : Stable.Live (names h) (chart selector) u v)
    (typedE : Assignment.Admissible (names h) e)
    (typedF : Assignment.Admissible (names h) f) (cut b : M) :
    ∃ g a d, Assignment.Admissible (names h) g ∧
      Free.Mask (names h) (chart selector) b a d ∧
      ∀ c, WF c → lt c cut → DistAgreement.Agree c e f →
        (∀ P : Prop, Free.Forces p s c e P → Free.Forces a d c g P) ∧
        (∀ P : Prop, Free.Forces u v c f P → Free.Forces a d c g P) := by
  obtain ⟨g,q,r,typed,target,carry⟩ := common left right typedE typedF cut
  obtain ⟨a,d,mask,keep⟩ := target b
  exact ⟨g,a,d,typed,mask,fun c formed small same =>
    ⟨fun P forced => ((carry c formed small same).1 P forced).mono keep,
     fun P forced => ((carry c formed small same).2 P forced).mono keep⟩⟩

#print axioms common
#print axioms table
#print axioms certificate
end LTF.RULES.AgreementCommon
