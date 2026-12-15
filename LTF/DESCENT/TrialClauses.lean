import LTF.DESCENT.TrialNames

/-! Logical obligations on an initial segment of one truth table. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant opposite arrow)
variable {M : Type} [Ops M]

def Flip (k : M) (V : M → Prop) := ∀ q e,
  lt (pair (opposite q) e) k → lt (pair q e) k →
  (V (pair (opposite q) e) ↔ ¬ V (pair q e))

def Imp (k : M) (V : M → Prop) := ∀ q c e,
  lt (pair (arrow q c) e) k → lt (pair q e) k → lt (pair c e) k →
  (V (pair (arrow q c) e) ↔ (V (pair q e) → V (pair c e)))

def Every (k : M) (V : M → Prop) := ∀ i q e f x,
  lt (pair (quant i q) e) k → lt (pair q f) k → Change e i x f →
  V (pair (quant i q) e) → V (pair q f)

def Witness (k : M) (V : M → Prop) := ∀ i q e f,
  lt (pair (quant i q) e) k → lt (pair q f) k →
  Change e i (fresh (pair (quant i q) e)) f →
  ¬ V (pair (quant i q) e) → ¬ V (pair q f)

def Logical (k : M) (V : M → Prop) := Flip k V ∧ Imp k V ∧ Every k V ∧ Witness k V

end LTF.DESCENT.Trial
