import LTF.TOP3.MatrixRules
import LTF.TOP3.MatrixTrial
import LTF.TOP3.RankMargin

/-! The cost of an inference is bounded by the same profile
count used to obtain the interval. No additional trial is used. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


variable {w z o : StateAt L P K j} {X : M}

open Syntax (peak width count box window)

theorem widthFits (m : M) : le (width (S (S m))) (count m) := by
  have w : le m (window m) :=
    le_trans (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _)))
      (le_of_lt (fst_lt_pair ..))
  have f : le (add (num 2) (S (S m))) (box m) := by
    rw [add_succ,add_succ,← succ_add,← succ_add,← numeral 2,← numeral 3]
    exact Wire.plusMono (le_of_lt (num_lt.mpr (by decide : 4 < 5))) w
  have z := pow_le_pow_two (le_trans f (le_of_lt (fst_lt_pair (box m) (box m))))
  rw [pow_add] at z
  exact le_trans (mul_le_mul_right (show le (num 3 : M) (pow (num 2) (num 2)) from
    by rw [← num_pow]; exact le_of_lt (num_lt.mpr (by decide))) _) z

theorem depthFits (h : lt a d) : le (depth a) (stages d) := by
  have q := Syntax.size (lt_trans h (Syntax.peakBound d))
  exact le_trans (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _)))
    (le_trans q (widthFits _))

theorem matrixRates (C : Chain T h H l X) (p : Env.Finite P b)
    (lines : Lines C.series (Env.edit p d) atom K R B v d)
    (leaves : Leaves C.series (Env.slots p d) atom K R d)
    (hi : le (add R (S (S (peak d)))) H) :
    Syntax.Rates d (RateCost C.series p K (S (peak d)) d B v) (stages d) := by
  have q := le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) R) hi
  refine ⟨rateCostDef C p lines hi _,fun u l => rateWeaken u l,?_,?_⟩
  · intro n a c l major minor
    change lt (arrow a c) d at l
    have low := lt_trans (Height.left ..) l
    have f := choose C (Env.liftFinite p d) lines leaves q low (Rank.spare l)
    apply rateWeaken (modusAt lines q l (Rank.fits l) f major minor)
    rw [add_comm (depth a)]
    exact add_le_add_left (depthFits low) n
  intro n a i l r
  change lt (quant i a) d at l
  exact rateWeaken (generalizeAt lines q l (Rank.fits l) r) (le_add_right ..)

#print axioms matrixRates
end LTF.TOP3.Command.Age.Matrix
