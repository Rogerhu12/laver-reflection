import LTF.EXPORT.Interface
import LTF.EXPORT.Ground
import LTF.EXPORT.Synchronized

/-! The selected generator conclusion and its numeral certificate feed
the independent translation of the original arithmetic instance. -/
namespace LTF.EXPORT
open LTF.A.Model
open LTF.A.Outer (fixed single instanceGraph)
open LTF.B.Recode

variable {M : Type} [Ops M]

/-- This translation leg uses the chosen numeral certificate. It does
not take the generated proof number as an input. -/
def FixedTranslation : Prop :=
  ∀ k u a b : M,
    sat (ext u (ext k Fin.elim0))
      (instanceGraph fixed (single (.var 1)) (.var 0)) →
    Synchronized.NumeralTicket k a b →
    ∃ v, Built (arrow (Logical.packCode (num 0) a (num B.sigmaHat.body.code)) v) ∧
      ∀ e, sat (outputEnv k u e v) I.Direct.independent.translate

/-- Check the remaining child types against the unchanged A4 consumer,
using one synchronized output and retaining the original u. -/
theorem outputs (input : B.UpperInput)
    (scheme : ∀ (D : Type) [Ops D] [IsPA D], B.Recode.SchemeRows D)
    (translation : ∀ (D : Type) [Ops D] [IsPA D], FixedTranslation (M := D)) :
    OutputConstruction := by
  intro D _ _ k u hi
  obtain ⟨d,q,a,b,_,built,ticket,eqn⟩ :=
    Synchronized.generated input Ground.closedRows (scheme D) k
  obtain ⟨v,move,tr⟩ := translation D k u a b hi ticket
  exact ⟨v,builtMP move (eqn ▸ built),tr⟩

theorem uniformFrom (input : B.UpperInput)
    (scheme : ∀ (D : Type) [Ops D] [IsPA D], B.Recode.SchemeRows D)
    (translation : ∀ (D : Type) [Ops D] [IsPA D], FixedTranslation (M := D)) :
    A.Period.Uniform :=
  ofOutputs (outputs input scheme translation)

#check outputs
#check uniformFrom
#print axioms outputs
#print axioms uniformFrom
end LTF.EXPORT
