import LTF.GROWTH.Small.Window

/-! Descent for the square bound uses the residue of the row itself.
An intermediate row is divisible by 2^(t+1), making the next
translated predecessor both larger and still inside the window. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem alignedGap (h : PowDiv r x) (g : PowDiv r y) (p : lt x y) : le (add x (P r)) y := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := g
  have r : lt u v := Classical.byContradiction fun e =>
    not_lt_of_le (mul_le_mul_left (le_of_not_lt e) _) p
  rw [← mul_succ]
  exact mul_le_mul_left (succ_le_of_lt r) _

theorem translateWindow (low : lt t (val2 s k)) (high : lt (val2 s k) (add t n))
    (l : lt (add t n) s) (e : S b = add k (P t)) : Window n t b ∧ PowDiv t k := by
  have m := lt_trans low high
  have d := (val2_spec (le_trans (succ_le_of_lt m) (le_of_lt l)) k).mp (succ_le_of_lt low)
  have g := (cutEven (succ_le_of_lt m)).mpr d
  have u := alignedGap g (powDiv_pow.mpr (succ_le_of_lt m)) (cutBound ..)
  have z : lt (num 0) (cut (add t n) k) := (zero_le _).resolve_right fun r =>
    not_lt_of_le ((val2_spec (le_of_lt l) _).mpr ((cutZero ..).mp r.symm)) high
  have w : lt (add (cut (add t n) k) (P t)) (P (add t n)) :=
    lt_of_lt_of_le (add_lt_add_left (pow_lt_pow_two (lt_succ_self t)) _) u
  have q := d.down (le_of_lt (lt_succ_self t))
  refine ⟨⟨by rw [e]; exact plusDiv t q,?_⟩,q⟩
  rw [e,cutEqLeft (cutCut (le_refl (add t n)) k).symm (P t),smallCut w]
  exact lt_add_of_pos_left z _

theorem descentStep (n : M) (en : n = P i) (q : lt (num 1) n) (cover : Covers C n)
    (room : lt (mul n n) s) (d : PowDiv i t) (cap : le (add t n) (mul n n))
    (h : Window n t a) (notLast : add (cut (add t n) (S a)) (P t) ≠ P (add t n))
    (ih : ∀ b, lt (cut (add t n) a) (cut (add t n) b) → Window n t b → Leap C n t b) :
    Leap C n t a := by
  have r := lt_of_le_of_lt cap room
  obtain ⟨x,y,⟨w,f,_,j⟩,u,v,z⟩ := crossing C h r q cover notLast
  let k := C.table.star a w
  have eq : val2 s k = J C a x := (C.table.action_spec ..).trans (congrArg (J C a) f)
  obtain ⟨b,g⟩ := pos_is_succ (lt_add_of_pos_right k (two_pow_pos t) |>
    lt_of_le_of_lt (zero_le _))
  obtain ⟨wb,base⟩ := translateWindow (k := k) (by rw [eq]; exact u)
    (by rw [eq]; exact v) r g.symm
  have higherAt {l} (h : le (add t n) l) (a₁ : le l s) : lt (cut l a) (cut l b) := by
    have value : lt (J C a (val2 s w)) l := by rw [f]; exact lt_of_lt_of_le v h
    exact lt_of_lt_of_le (higher C a₁ value)
      (markAbove (le_trans (le_add_right ..) h) base g.symm)
  have step := ih b (higherAt (le_refl _) (le_of_lt r)) wb
  refine backward C ?_ (fun _ => le_of_lt (higherAt cap (le_of_lt room))) step
  have bound : le (J C b n) (J C k (add t n)) := by
    rw [en] at r ⊢
    exact (addAny C d r base g.symm).1
  have stop : J C k (J C a y) = J C a n :=
    (C.table.act_intertwine ..).trans (congrArg (J C a) j)
  exact le_trans bound (le_trans (C.table.act_mono z) (.inr stop))

theorem leap (q : lt (num 1) (P i)) (cover : Covers C (P i))
    (room : lt (mul (P i) (P i)) s) (d : PowDiv i t)
    (cap : le (add t (P i)) (mul (P i) (P i))) (h : Window (P i) t a) :
    Leap C (P i) t a := by
  let n := P i
  let R := fun x => ∀ b, x = cut (add t n) b → Window n t b → Leap C n t b
  have df : Definable R := by unfold R Window Leap; small_def
  refine descending (n := P (add t n)) df ?_ (le_of_lt (cutBound (add t n) a)) a rfl h
  intro x _ down b e v
  by_cases last : add (cut (add t n) (S b)) (P t) = P (add t n)
  · exact maxLeap C room (lt_of_le_of_lt cap room) (two_pow_pos _) last
  exact descentStep C n rfl q cover room d cap v last
    (fun y hi => down _ (by rw [e]; exact hi) (le_of_lt (cutBound ..)) y rfl)

#print axioms leap
end LTF.GROWTH.Small
