import LTF.GROWTH.Small.Burst
import LTF.GROWTH.Small.NextCover
import LTF.GROWTH.Square

/-! Uniform scaling at every internal scale 2^(2^m), in a single
certified table. The room bound is strict so none of the displayed
action values is a clipped representative. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem fixedZero (p : lt (num 0) n) (e : S (S z) = P n) :
    J C z (num 0) = num 0 := by
  rw [firstValue]
  have d : PowDiv n (S (S z)) := by rw [e]; exact powDiv_pow.mpr (le_refl _)
  refine le_antisymm (le_of_not_lt ?_) (zero_le _)
  intro h
  exact innerOdd zero_lt_one (d.down (by rw [numeral 0]; exact succ_le_of_lt p))
    (by rw [numeral 0]; exact succ_le_of_lt h) ((val2_spec (val2_bound ..) _).mp (le_refl _))

theorem scaleFromBurst (p : lt (num 0) n) (room : lt (mul n n) s)
    (e : S (S z) = P n) (l : le j n) (h : Burst C n z j) :
    J C z j = mul n j := by
  obtain ⟨y,r⟩ := pos_is_succ (two_pow_pos j)
  have f : J C y (num 0) = j := by
    rw [firstValue,← r]
    exact val2_pow (le_trans l (le_trans (le_mul_of_pos_right _ p) (le_of_lt room)))
  have u := h _ _ y (powDiv_zero _) (two_pow_pos _) (evZero C _ _)
    (by rw [zero_add]; exact r.symm)
  rw [zero_add] at u
  have low : lt (mul n j) (top n) := lt_succ.mpr (mul_le_mul_left l n)
  have g : J C (C.table.star z y) (num 0) = mul n j := by
    rw [firstValue]
    apply valFromCut (succ_le_of_lt room) low
    exact (cutEqLeft (cutCut (le_refl (top n)) (C.table.star z y)).symm (num 1)).trans
      ((congrArg (cut (top n)) u).trans (smallCut (pow_lt_pow_two low)))
  have act : J C (C.table.star z y) (J C z (num 0)) = J C z (J C y (num 0)) :=
    C.table.act_intertwine ..
  rw [fixedZero C p e,f,g] at act
  exact act.symm

theorem scaleFromCover (q : lt (num 1) (P i)) (cover : Covers C (P i))
    (room : lt (mul (P i) (P i)) s) : Scaling C (P i) :=
  fun _ e _ l => scaleFromBurst C (two_pow_pos _) room e l (burst C q cover room e l)

theorem sizeLarge (m : M) : lt (num 1) (Scale.size m) := by
  have a := pow_lt_pow_two (two_pow_pos m)
  rwa [pow_zero] at a

theorem covering (m : M) (room : lt (Scale.size m) s) : Covers C (Scale.size m) := by
  let R := fun j => lt (Scale.size j) s → Covers C (Scale.size j)
  have df : Definable R := by unfold R Covers Straddles Three Scale.size; small_def
  refine induction_on m df ?_ ?_ room
  · unfold R
    rw [Scale.base]
    exact fun _ => coverTwo C
  intro j ih l
  change lt (Scale.size (S j)) s at l
  rw [Scale.square] at l
  have smaller := lt_of_le_of_lt (le_mul_of_pos_right _ (two_pow_pos _)) l
  have y := ih smaller
  rw [Scale.square]
  exact coversSquare C y (scaleFromCover C (sizeLarge _) y l) (sizeLarge _) l

theorem scale (m : M) (room : lt (mul (Scale.size m) (Scale.size m)) s) :
    Scaling C (Scale.size m) :=
  scaleFromCover C (sizeLarge m)
    (covering C m (lt_of_le_of_lt (le_mul_of_pos_right _ (two_pow_pos _)) room)) room

#print axioms scale
end LTF.GROWTH.Small
