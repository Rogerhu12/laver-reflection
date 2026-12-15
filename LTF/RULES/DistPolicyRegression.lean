import LTF.RULES.Undecided
import LTF.H6.FreeInversion

/-! Regression for a tempting union of the fixed-antecedent policies.
Both antecedents P and ¬P can lack persistent positive signs at the
same actual-selector environment. Setting every such antecedent false
cannot define one Boolean table. This does not refute simultaneous
satisfaction of the distribution axioms themselves. -/
namespace LTF.RULES.DistPolicyRegression
open LTF.A.Model LTF.H6
open Choice (chart negCode)
open Tower (names selector)

variable {M : Type} [Ops M] [IsPA M]

theorem cannotSetBothFalse (a : M) :
    ¬ ∃ t : M, Free.Laws (S (negCode a)) t ∧ ¬ bit t a ∧ ¬ bit t (negCode a) := by
  rintro ⟨t,laws,noA,noNegA⟩
  exact noNegA (((laws _ (lt_succ_self _) a).1 rfl).mpr noA)

theorem actual : ∃ x : M,
    Assignment.Admissible (names (num 0)) (pair x (num 0)) ∧
    (¬ Free.Positive (names (num 0)) (chart selector)
      (Paths.denial 4) (pair x (num 0))) ∧
    (¬ Free.Positive (names (num 0)) (chart selector)
      (negCode (Paths.denial 4)) (pair x (num 0))) ∧
    ¬ ∃ t : M, Free.Laws (S (negCode (Paths.denial 4))) t ∧
      ¬ bit t (Paths.denial 4) ∧ ¬ bit t (negCode (Paths.denial 4)) := by
  obtain ⟨x,dx,nonord,large⟩ := Chains.large (KFailure.body 4 : M)
  have undecided := Paths.noSigns4 dx nonord large
  exact ⟨x,Paths.base dx,undecided.1,
    fun positive => undecided.2 (Free.negativeOfNeg positive),cannotSetBothFalse _⟩

#print axioms cannotSetBothFalse
#print axioms actual
end LTF.RULES.DistPolicyRegression
