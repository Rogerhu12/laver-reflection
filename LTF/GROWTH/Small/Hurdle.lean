import LTF.GROWTH.Small.Split

/-! Descending induction pays for the missed boundary. A perfect
fit at the far end forces a whole interval of zero bits. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem directGap (e : t = add u d) (l : lt (add t d) s) (h : le t (J C a u)) :
    le (add t d) (J C a t) ∧
      (le (P t) (cut (add t d) a) → lt (add t d) (J C a t)) := by
  have weak (v : le (J C a t) (add t d)) : le (add t d) (J C a t) :=
    le_trans (add_le_add_right h d) (by
      have b := lt_of_le_of_lt v l
      rw [e] at b ⊢
      exact stepGap C b)
  constructor
  · exact le_of_not_lt fun w => not_lt_of_le (weak (le_of_lt w)) w
  intro large
  apply Classical.byContradiction
  intro small
  have w : le (J C a (add u d)) (add t d) := by rw [← e]; exact le_of_not_lt small
  have cutOff := filled C h w l
  have q := cutLink (le_of_lt (lt_succ_self (add t d))) cutOff
  have v := cutBound t a
  rw [q,smallCut (lt_of_lt_of_le v (pow_le_pow_two (le_add_right ..)))] at large
  exact not_lt_of_le large v

theorem higher (l : le r s) (h : lt (J C a (val2 s w)) r) :
    lt (cut r a) (cut r (C.table.star a w)) :=
  (evRise C l a w).resolve_left (fun z => not_lt_of_le ((evDiv C l w).mp z) h)

theorem hurdle (ih : ∀ j, lt j t → Shift C j) (d : PowDiv i u)
    (e : t = add u (P i)) (l : lt (add t (P i)) s) : Hurdle C t (P i) := by
  let R := fun x => ∀ a, x = cut t a → ¬ PowDiv t a →
    le (add t (P i)) (J C a t) ∧ (le (P t) (cut (add t (P i)) a) → lt (add t (P i)) (J C a t))
  have dr : Definable R := by unfold R; small_def
  have lt₀ := le_add_right t (P i)
  have top := lt_of_le_of_lt lt₀ l
  intro a p
  refine descending (n := P t) dr ?_ (le_of_lt (cutBound t a)) a rfl p
  intro x _ down v eq nz
  by_cases g : lt (J C v u) t
  · obtain ⟨y,z,⟨w,cw,_,r⟩,hy,hz⟩ := dyadCross C ih top nz d e g
    let m := C.table.star v w
    have hi : lt (J C v (val2 s w)) t := by rw [cw]; exact hy
    have inc : lt x (cut t m) := by rw [eq]; exact higher C (le_of_lt top) hi
    have nonzero : ¬ PowDiv t m := by
      rw [← cutZero]
      intro h
      rw [h] at inc
      exact not_lt_zero _ inc
    obtain ⟨lower,strong⟩ := down _ inc (le_of_lt (cutBound t m)) m rfl nonzero
    have lift : le (J C m t) (J C v t) := by
      have f : J C m (J C v z) = J C v t :=
        (C.table.act_intertwine v w z).trans (congrArg (J C v) r)
      exact le_trans (C.table.act_mono hz) (.inr f)
    exact ⟨le_trans lower lift,fun h => lt_of_lt_of_le
      (strong (le_trans h (le_of_lt (higher C (le_of_lt l) (lt_of_lt_of_le hi lt₀))))) lift⟩
  exact directGap C e l (le_of_not_lt g)

theorem shift (t : M) : Shift C t := by
  have d : Definable (Shift C) := by
    unfold Definable Shift Hurdle Stretch
    small_def
  refine strong_induction_on t d ?_
  intro x ih i u h e l
  have v := hurdle C ih h e l
  exact ⟨v,stretch C l v⟩

#print axioms shift
end LTF.GROWTH.Small
