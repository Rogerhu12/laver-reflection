import LTF.GROWTH.Small.Calibration

/-! The common prefix, in the same occurrence of the table that
realizes Least. Rows on this spine can be moved by conjugation. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

variable {f : M → M}

theorem spineOfScale (a : Ladder (tip r) f) (l : lt (f (tip r)) s)
    (p : lt (num 0) s) (g : Multiplies C n z) (high : lt (f (S (S r))) n)
    (e : s = S (J C (num 1) (mul n (f (S (S r)))))) :
    ∃ K A, Spine C r K A ∧ A (num 1) = num 1 ∧ A (num 2) = J C (num 1) n := by
  let V := C.table.star (num 1) z
  have last := alphaNext C a l (lt_succ_self _) g (le_of_lt high)
  have live : lt (alpha C z f (tip r)) s :=
    lt_of_lt_of_le (lt_succ_self _) (.inr ((congrArg S last).trans e.symm))
  refine ⟨C.table.star V (num 1),alpha C z f,
    ⟨graphComp (F := f) (G := J C V) a.graph (definableAct C V),
      ?_,C.table.star_lt ..,?_,live,?_⟩,
    alphaStart C a l p g high⟩
  · unfold alpha
    rw [a.zero,fixedHead C p]
  · intro i j h u
    exact C.table.act_strict (earlier C live (a.mono (le_trans (le_of_lt h) u))) (a.inc h u)
  intro i b
  exact (C.table.act_intertwine ..).trans (congrArg (J C V) (readLadder C a l b))

theorem startSpine (a : Ladder (tip r) f) (q : le (num 32) (Scale.size m))
    (w : lt (f (S (S r))) (Scale.size m))
    (h : Least (S (mul (Scale.size m) (f (S (S r))))) s)
    (e : s = S (J C (num 1) (mul (Scale.size m) (f (S (S r)))))) :
    ∃ K A, Spine C r K A ∧ A (num 1) = num 1 ∧ A (num 2) = J C (num 1) (Scale.size m) := by
  have live := a.lastSmall h (le_mul_of_pos_left (two_pow_pos _) _)
  have v := scaleRoom C q (a.before.pos (zero_lt_succ _)) e
  obtain ⟨z,u⟩ := predTwo (sizeLarge m)
  exact spineOfScale C a live (lt_of_le_of_lt (zero_le _) live) (scale C m v z u) w e

#print axioms startSpine
end LTF.GROWTH.Small
