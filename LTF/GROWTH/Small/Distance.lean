import LTF.GROWTH.Small.Consecutive

/-! Strict increase below saturation gives quantitative spacing.
All estimates are at the given level, with a live final endpoint. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem threeSpace (h : Three C (num 0) x y) (p : lt y s) : le (add x x) y := by
  obtain ⟨a,_,u,v⟩ := h
  have e : J C a (add (num 0) x) = y := by rw [zero_add,v]
  have g := stepGap C (a := a) (i := num 0) (n := x) (by rw [e]; exact p)
  rwa [u,e] at g

theorem inputLow (h : lt (J C a i) s) : lt i s := by
  apply Classical.byContradiction
  intro bad
  rw [show J C a i = s from C.table.action_full (le_of_not_lt bad) _] at h
  exact lt_irrefl _ h

theorem earlier (h : lt (J C a n) s) (b : le i n) : lt (J C a i) s :=
  lt_of_le_of_lt (C.table.act_mono b) h

theorem exponential (q : lt (num 2) s) (l : lt (J C (num 1) n) s) :
    le (P n) (J C (num 1) n) := by
  let R := fun i => le (P i) (J C (num 1) i)
  have d : Definable R := by unfold R; small_def
  apply reach d _ _ (le_refl n)
  · unfold R P
    rw [pow_zero,firstOne C (lt_trans zero_lt_two q)]
    exact le_refl _
  intro i r ih
  unfold R at ih ⊢
  rw [two_pow_succ]
  have p := earlier C l (succ_le_of_lt r)
  have g := threeSpace C (consecutive C (inputLow C p) q) p
  exact le_trans (le_trans (add_le_add_left ih _) (add_le_add_right ih _)) g

theorem consecutiveGap (h : J C a (num 0) = t) (g : le (add t n) (J C a (num 1)))
    (live : lt (J C a (S i)) s) :
    le (add (J C a i) n) (J C a (S i)) := by
  obtain ⟨b,u,v,_⟩ := adjacent C (inputLow C live) a
  rw [h] at u
  have high := C.table.act_mono (a := b) g
  change le (J C b (add t n)) (J C b (J C a (num 1))) at high
  rw [v] at high
  exact le_trans (by rw [← u]; exact stepGap C (lt_of_le_of_lt high live)) high

theorem spanGap (h : J C a (num 0) = t) (g : le (add t n) (J C a (num 1)))
    (live : lt (J C a (add i k)) s) :
    le (add (J C a i) (mul n k)) (J C a (add i k)) := by
  let R := fun j => le (add (J C a i) (mul n j)) (J C a (add i j))
  have d : Definable R := by unfold R; small_def
  apply reach d _ _ (le_refl k)
  · unfold R
    rw [mul_zero,add_zero,add_zero]
    exact le_refl _
  intro j r ih
  have p := earlier C live (add_le_add_left (succ_le_of_lt r) i)
  rw [add_succ] at p
  unfold R at ih ⊢
  rw [mul_succ,← add_assoc,add_succ]
  exact le_trans (add_le_add_right ih n) (consecutiveGap C h g p)

#print axioms exponential
#print axioms spanGap
end LTF.GROWTH.Small
