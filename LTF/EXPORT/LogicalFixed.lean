import LTF.EXPORT.LogicalZFCore
import LTF.EXPORT.LogicalConnectives

namespace LTF.EXPORT.Logical
open LTF.A.Model LTF.B.Recode LTF.EXPORT.SchemeLogic
open LTF.B.FromTape
open LTF.C.Hilbert LTF.C.Hilbert.Formula
variable {M : Type} [Ops M] [IsPA M]

/-- Keep the source's consecutive names symbolic while comparing trees. -/
private def risingName : Nat → M
  | 0 => num 0
  | i+1 => S (risingName i)

private def risingCode : B.Fm → M
  | .eq i j => eqCode (risingName i) (risingName j)
  | .mem i j => memCode (risingName i) (risingName j)
  | .neg p => notCode (risingCode p)
  | .imp p q => arrow (risingCode p) (risingCode q)
  | .all i p => universal (risingName i) (risingCode p)

private theorem risingNumeral (i : Nat) : (risingName i : M) = num i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [risingName,ih,numeral]

private theorem risingFormula (p : B.Fm) : (risingCode p : M) = num p.code := by
  induction p with
  | eq i j => rw [risingCode,risingNumeral,risingNumeral,codeEqual]
  | mem i j => rw [risingCode,risingNumeral,risingNumeral,codeMember]
  | neg p ih => rw [risingCode,ih,codeNot]
  | imp p q ih jh => rw [risingCode,ih,jh,codeArrow]
  | all i p ih => rw [risingCode,risingNumeral,ih,codeAll]

private theorem fixedBy (p : Formula) (z : LaverReflection.Z)
    (member : z ∈ LaverReflection.fixedZF)
    (eq : (risingCode (toB p) : M) =
      Source.closedCode (z (LaverReflection.N 0))) : Built (formulaCode p : M) :=
  builtFixed ⟨z,member,(risingFormula (toB p)).symm.trans eq⟩ (formulaFormed p)

def independentEmpty : Formula := ex 0 (all 1 (neg (mem 1 0)))
def independentFoundation : Formula :=
  all 0 (imp (neg (all 1 (neg (mem 1 0)))) (ex 1 (memberMin 0)))
def independentInfinity : Formula := ex 0 (conj
  (ex 1 (conj (mem 1 0) (all 2 (neg (mem 2 1)))))
  (all 1 (imp (mem 1 0) (ex 2 (conj (mem 2 0)
    (all 3 (iff (mem 3 2) (imp (neg (mem 3 1)) (eq 3 1)))))))))

theorem extensionalityBuilt : Built (num B.ZAx.ext.form.code : M) := by
  apply fixedBy extensionality (LaverReflection.fixedZF[0]'(by decide))
    (by simp [LaverReflection.fixedZF])
  rfl

theorem pairBuilt : Built (num B.ZAx.pair.form.code : M) := by
  apply fixedBy pairing (LaverReflection.fixedZF[2]'(by decide))
    (by simp [LaverReflection.fixedZF])
  rfl

theorem unionBuilt : Built (num B.ZAx.union.form.code : M) := by
  apply fixedBy unionAx (LaverReflection.fixedZF[3]'(by decide))
    (by simp [LaverReflection.fixedZF])
  rfl

theorem powerBuilt : Built (num B.ZAx.power.form.code : M) := by
  apply fixedBy powerAx (LaverReflection.fixedZF[4]'(by decide))
    (by simp [LaverReflection.fixedZF])
  rfl

theorem independentEmptyBuilt : Built (formulaCode independentEmpty : M) := by
  apply fixedBy independentEmpty (LaverReflection.fixedZF[1]'(by decide))
    (by simp [LaverReflection.fixedZF])
  rfl

theorem independentFoundationBuilt : Built (formulaCode independentFoundation : M) := by
  apply fixedBy independentFoundation (LaverReflection.fixedZF[6]'(by decide))
    (by simp [LaverReflection.fixedZF])
  rfl

theorem independentInfinityBuilt : Built (formulaCode independentInfinity : M) := by
  apply fixedBy independentInfinity (LaverReflection.fixedZF[5]'(by decide))
    (by simp [LaverReflection.fixedZF])
  rfl

theorem emptyBuilt : Built (num B.ZAx.empty.form.code : M) :=
  alphaBuilt 8 (p := independentEmpty) (q := ex 0 (all 7 (neg (mem 7 0))))
    (by decide) independentEmptyBuilt

theorem foundationBuilt : Built (num B.ZAx.foundation.form.code : M) :=
  alphaBuilt 16 (p := independentFoundation) (q := regular)
    (by decide) independentFoundationBuilt

private def seed : Formula := all 7 (neg (mem 7 4))
private def swapped : Formula := conj (ex 4 (conj (mem 4 6) seed))
  (all 4 (imp (mem 4 6) (ex 5 (conj (mem 5 6) (Formula.succAt 4 5)))))

private theorem infinityExchange :
    Implies (formulaCode (ex 6 swapped) : M) (formulaCode infinite) := by
  have first := formulaExists (M := M) 4 (formulaSwap (mem 4 6) seed)
  have secondPart := formulaAllMap (M := M) 4
    (formulaArrowMap (formulaRefl (mem 4 6))
      (formulaExists 5 (formulaSwap (mem 5 6) (Formula.succAt 4 5))))
  exact formulaExists 6 (formulaConjMap first secondPart)

theorem infinityBuilt : Built (num B.ZAx.infinity.form.code : M) := by
  have source := alphaBuilt (M := M) 32 (p := independentInfinity) (q := ex 6 swapped)
    (by decide) independentInfinityBuilt
  exact builtMP infinityExchange.2.2 source

end LTF.EXPORT.Logical
