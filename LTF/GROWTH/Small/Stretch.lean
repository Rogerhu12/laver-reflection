import LTF.GROWTH.Small.Span

/-! From a gap for nonmultiples to the translation row.
Block boundaries use congruences modulo exactly one extra bit. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

def Hurdle (t d : M) := ∀ a, ¬ PowDiv t a →
  le (add t d) (J C a t) ∧
    (le (P t) (cut (add t d) a) → lt (add t d) (J C a t))

def Stretch (t d : M) := ∀ a, S a = P t → ∀ i, le i d → J C a i = add t i

def Shift (t : M) :=
  ∀ e u, PowDiv e u → t = add u (P e) → lt (add t (P e)) s →
    Hurdle C t (P e) ∧ Stretch C t (P e)

theorem linearStep (room : lt (add t d) s) (f : Hurdle C t d)
    (base : PowDiv t k) (high : le (P t) k)
    (bound : le (add k (P t)) (P (add t d))) (i : M) (l : lt i (P t))
    (u : lt (num 0) i) :
    ev C (S (add t d)) (add k i) (S k) = S (add k i) := by
  have live := lt_of_lt_of_le (add_lt_add_left l k) bound
  have neq : ¬ PowDiv t (add k i) := by
    rw [← cutZero,cutLeft _ _ base,smallCut l]
    exact fun e => lt_irrefl _ (e ▸ u)
  have big : le (P t) (cut (add t d) (add k i)) := by
    rw [smallCut live]
    exact le_trans high (le_add_right ..)
  have gap := succ_le_of_lt ((f _ neq).2 big)
  have td : le (S (add t d)) s := succ_le_of_lt room
  have zero : ev C (S (add t d)) (add k i) k = num 0 := by
    apply (evDiv C td k).mpr
    exact le_trans gap (C.table.act_mono
      ((val2_spec (le_trans (le_add_right ..) (le_of_lt room)) k).mpr base))
  have small : lt (S (add k i)) (P (S (add t d))) :=
    lt_of_le_of_lt (succ_le_of_lt live) (pow_lt_pow_two (lt_succ_self _))
  exact (evRestart C td zero (num 1)).trans ((evOne C td _).trans (smallCut small))

theorem linearBlock (room : lt (add t d) s) (f : Hurdle C t d)
    (high : lt (num 0) j) (low : lt j (P d)) :
    ev C (S (add t d)) (mul (P t) j) (P t) = mul (P t) (S j) := by
  let k := mul (P t) j
  have bound : le (add k (P t)) (P (add t d)) := by
    unfold k P
    rw [← mul_succ,pow_add]
    exact mul_le_mul_left (succ_le_of_lt low) _
  have td := succ_le_of_lt room
  rw [mul_succ]
  apply reach (P := fun i => lt (num 0) i → ev C (S (add t d)) k i = add k i)
    (by small_def) (fun e => (lt_irrefl _ e).elim) _ (le_refl _) (two_pow_pos _)
  intro i b ih _
  rw [add_succ]
  rcases zero_le i with pos|z
  · rw [evStep C td,ih pos]
    exact linearStep C room f ⟨j,rfl⟩ (le_mul_of_pos_right _ high) bound _ b pos
  rw [← z,← numeral 0,add_zero,evOne C td]
  have one : le (num 1) (P t) := by rw [numeral 0]; exact succ_le_of_lt (two_pow_pos t)
  exact smallCut (lt_of_le_of_lt (le_trans
    (add_le_add_left one k) bound)
    (pow_lt_pow_two (lt_succ_self _)))

#print axioms linearBlock
end LTF.GROWTH.Small
