import LTF.GROWTH.Small.Evaluate

/-! Growth and valuation tests for the original action. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem evSharp (b : lt i s) (p : ¬ PowDiv (S i) a) : le (S i) (J C a i) := by
  have t := succ_le_of_lt b
  obtain ⟨j,l,e,h⟩ := evPeriod C t a
  have ji : le j i := by
    rcases l with y|y
    · exact lt_succ.mp y
    subst j
    have f := (zero_le (cut (S i) a)).resolve_right (fun z => p ((cutZero ..).mp z.symm))
    exact (not_lt_of_le h (lt_add_of_pos_left f _)).elim
  exact (evPow C t (le_of_lt b) a).mp ((e _).mpr (powDiv_pow.mpr ji))

theorem evHalf (b : lt r s) (p : ¬ PowDiv (S r) a) (h : PowDiv r x) :
    ev C (S r) a x = num 0 := by
  apply (evDiv C (succ_le_of_lt b) x).mpr
  exact le_trans (evSharp C b p) (C.table.act_mono ((val2_spec (le_of_lt b) x).mpr h))

theorem evVal (b : lt r s) (e : val2 s x = r) : cut (S r) x = P r := by
  have t := succ_le_of_lt b
  have m : cut r x = num 0 := (cutZero ..).mpr ((val2_spec (le_of_lt b) x).mp (.inr e.symm))
  have q := cutDouble r x
  rw [m,zero_add] at q
  exact q.resolve_left (fun z => not_lt_of_le
    ((val2_spec t x).mpr ((cutZero ..).mp z)) (by rw [e]; exact lt_succ_self _))

theorem gapBit (b : lt (J C a i) s) : lt (cut (S (J C a i)) a) (P (J C a i)) := by
  let r := J C a i
  have h : ev C (S r) a (P i) = P r := evVal b rfl
  have rise := evRise C (succ_le_of_lt b) a (P i)
  rw [h] at rise
  exact rise.resolve_left fun p => lt_irrefl _ (p ▸ two_pow_pos r)

theorem crit (b : lt (val2 s a) s) : lt (val2 s a) (J C a (val2 s a)) := by
  have f : ¬ PowDiv (S (val2 s a)) a := fun r =>
    not_lt_of_le ((val2_spec (succ_le_of_lt b) a).mpr r) (lt_succ_self _)
  exact lt_of_lt_of_le (lt_succ_self _) (evSharp C b f)

theorem stepGap (h : lt (J C a (add i n)) s) :
    le (add (J C a i) n) (J C a (add i n)) := by
  let R := fun x => lt (J C a (add i x)) s → le (add (J C a i) x) (J C a (add i x))
  have d : Definable R := by unfold R; small_def
  refine induction_on n d ?_ ?_ h
  · intro _
    rw [add_zero,add_zero]
    exact le_refl _
  intro j ih e
  rw [add_succ] at e
  have lo := lt_of_le_of_lt (C.table.act_mono (le_of_lt (lt_succ_self _))) e
  rw [add_succ,add_succ]
  exact succ_le_of_lt (lt_of_le_of_lt (ih lo) (C.table.act_strict lo (lt_succ_self _)))

#print axioms gapBit
#print axioms stepGap
end LTF.GROWTH.Small
