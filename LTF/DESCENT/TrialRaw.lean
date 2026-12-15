import LTF.DESCENT.TrialSource
import LTF.DESCENT.TrialRawLaws

/-! A single choice of the raw table supplies both the internal
scheme instances and the fixed tests needed on the first quotient. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.B.HeadCheck
open LTF.TOP2.Branch
open LTF.TOP3.Command.Heredity.Expiry
open LTF.LA2.Checker (WF)
variable {M X : Type} [Ops M] [IsPA M]

theorem supported (ρ : Fin 8 → M) (bad : SatCtx (base ρ) I.Schedule.bad) :
    ∃ V : M → Prop, Definable V ∧ Truth V ∧ Atomic V ∧
      (∀ q z, Source q z → ∀ e, V (pair q e)) ∧ (∀ x y, R V x y → ¬ R V y x) ∧
      ∀ f ∈ support, ∀ e, V (pair (num f.code) e) :=
  modelWith paySupport ρ bad

#print axioms supported
end LTF.DESCENT.Trial
