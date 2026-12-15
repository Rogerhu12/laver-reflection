import LTF.RULES.MatrixBooleanThree
import LTF.TOP3.NameInfLaw

/-! The existing literal infinity code, with exact formula depths
and conservative polarity ranks.  Its whole cost is 85 original
positions, bounded by the unchanged profile count at peak at least eight. -/
namespace LTF.RULES.MatrixInfinitySyntax
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open Names (basePoint nextPoint closure succTest inductiveSet)
open MatrixPairSyntax (both either member)
open MatrixBooleanThree
variable {M : Type} [Ops M] [IsPA M] {i j k r d p a b : M}

def zeroBody (j r : M) := quant r (opposite (member r j))
def baseInner (i j r : M) := both (zeroBody j r) (member j i)
def nextInner (i j k r : M) := both (quant r (succTest j k r)) (member k i)
def inner (i j k r : M) := both (basePoint i j r) (closure i j k r)

private theorem leaf (i j : M) : Small (num 1) (member i j) :=
  MatrixNumeralRead.leafSmall (by rw [numeral 0]; exact le_refl _)
    (notNode (by decide : 1 < 2) i j)

private theorem equality (i j : M) : Small (num 1) (equal i j) :=
  MatrixNumeralRead.leafSmall (by rw [numeral 0]; exact le_refl _)
    (notNode (by decide : 0 < 2) i j)

private theorem existsSmall (small : Small p a) : Small (S p) (existsC b a) :=
  flipSmall (quantSmall (flipSmall small))

theorem zeroSmall : Small (num 2) (zeroBody j r) := by
  rw [show (num 2 : M) = S (num 1) from numeral 1]
  exact quantSmall (b := r) (flipSmall (leaf r j))

theorem baseSmall : Small (num 2) (baseInner i j r) :=
  bothSmall zeroSmall (raiseSmall (leaf j i) (le_of_lt (num_lt.mpr (by decide : 1 < 2))))

theorem successorSmall : Small (num 1) (succTest j k r) :=
  tripleSmall (leaf r k) (leaf r j) (equality r j)

theorem nextSmall : Small (num 2) (nextInner i j k r) := by
  have universal : Small (num 2) (quant r (succTest j k r)) := by
    simpa only [← numeral] using quantSmall (b := r) (successorSmall (j := j) (k := k) (r := r))
  exact bothSmall universal (raiseSmall (leaf k i) (le_of_lt (num_lt.mpr (by decide : 1 < 2))))

theorem basePointSmall : Small (num 3) (basePoint i j r) := by
  rw [show (num 3 : M) = S (num 2) from numeral 2]
  exact existsSmall (b := j) (baseSmall (i := i) (j := j) (r := r))

theorem nextPointSmall : Small (num 3) (nextPoint i j k r) := by
  rw [show (num 3 : M) = S (num 2) from numeral 2]
  exact existsSmall (b := k) (nextSmall (i := i) (j := j) (k := k) (r := r))

theorem closureSmall : Small (num 4) (closure i j k r) := by
  have body := arrowSmall
    (raiseSmall (leaf j i) (le_of_lt (num_lt.mpr (by decide : 1 < 3))))
    (nextPointSmall (i := i) (j := j) (k := k) (r := r))
  rw [show (num 4 : M) = S (num 3) from numeral 3]
  exact quantSmall (b := j) body

theorem innerSmall : Small (num 4) (inner i j k r) :=
  bothSmall (raiseSmall basePointSmall (le_of_lt (num_lt.mpr (by decide : 3 < 4)))) closureSmall

theorem baseSpare (three : le (num 3) p) : Spare p (baseInner i j r) := by
  apply spareOf baseSmall
  rw [← numeral 2]
  exact three

theorem nextSpare (three : le (num 3) p) : Spare p (nextInner i j k r) := by
  apply spareOf nextSmall
  rw [← numeral 2]
  exact three

theorem innerSpare (five : le (num 5) p) : Spare p (inner i j k r) := by
  apply spareOf innerSmall
  rw [← numeral 4]
  exact five

private theorem memberDepth (i j : M) : depth (member i j) = num 1 :=
  depthLeaf (notNode (by decide : 1 < 2) i j)

private theorem equalityDepth (i j : M) : depth (equal i j) = num 1 :=
  depthLeaf (notNode (by decide : 0 < 2) i j)

theorem successorDepth : depth (succTest j k r) = num 20 :=
  depthTriple (memberDepth r k) (memberDepth r j) (equalityDepth r j)

theorem zeroDepth : depth (zeroBody j r) = num 4 := by
  simp only [zeroBody,depthAll,depthNeg,memberDepth,← numeral]

theorem baseDepth : depth (baseInner i j r) = num 9 := by
  simp only [baseInner,both,depthNeg,depthImp,zeroDepth,memberDepth,← numeral,← num_add]

theorem nextDepth : depth (nextInner i j k r) = num 27 := by
  simp only [nextInner,both,depthNeg,depthImp,depthAll,successorDepth,memberDepth,
    ← numeral,← num_add]

theorem basePointDepth : depth (basePoint i j r) = num 13 := by
  change depth (opposite (quant j (opposite (baseInner i j r)))) = num 13
  simp only [depthNeg,depthAll,baseDepth,← numeral]

theorem nextPointDepth : depth (nextPoint i j k r) = num 31 := by
  change depth (opposite (quant k (opposite (nextInner i j k r)))) = num 31
  simp only [depthNeg,depthAll,nextDepth,← numeral]

theorem closureDepth : depth (closure i j k r) = num 36 := by
  change depth (quant j (arrow (member j i) (nextPoint i j k r))) = num 36
  simp only [depthAll,depthImp,nextPointDepth,memberDepth,
    ← numeral,← num_add]

theorem innerDepth : depth (inner i j k r) = num 53 := by
  simp only [inner,both,depthNeg,depthImp,basePointDepth,closureDepth,← numeral,← num_add]

theorem costFits (eight : le (num 8) (Syntax.peak d)) : le (num 85) (stages d) := by
  have exponent : le (num 5) (S (S (add (Syntax.peak d) (Syntax.peak d)))) :=
    le_trans (le_trans (le_of_lt (num_lt.mpr (by decide : 5 < 8))) eight)
      (le_trans (le_add_right ..)
        (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))))
  have growth := mul_le_mul_left (pow_le_pow_two exponent) (num 3)
  have low : le (num 85 : M) (Syntax.width (num 5)) := by
    rw [Syntax.width,← num_pow,← num_mul]
    exact le_of_lt (num_lt.mpr (by decide : 85 < 3 * 2 ^ 5))
  exact le_trans low (le_trans growth (widthFits _))

theorem literal : (num LTF.B.ZAx.infinity.form.code : M) =
    inductiveSet (num 6) (num 4) (num 5) (num 7) :=
  H6.Free.Infinity.label

#print axioms innerSpare
#print axioms innerDepth
#print axioms costFits
#print axioms literal
end LTF.RULES.MatrixInfinitySyntax
