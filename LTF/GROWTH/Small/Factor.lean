import LTF.GROWTH.Small.Jump

/-! A row of period dividing 2^p factors through the projected
table at p. This works for a saturated action as well. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem evDown (h : le r l) (a x : M) : cut r (ev C l a x) = ev C r a x :=
  cutCut h _

theorem evSmall (r a x : M) : cut r (ev C r a x) = ev C r a x :=
  smallCut (evBound ..)

theorem evForget (b : le l s) (e : ev C l a (P n) = num 0) (x : M) :
    ev C l a x = ev C l a (cut n x) := by
  obtain ⟨j,_,p,_⟩ := evPeriod C b a
  have f := powDiv_pow.mp ((p _).mp e)
  obtain ⟨u,v⟩ := (remCut n x).2
  have z := (p _).mpr (PowDiv.down (x := mul (P n) u) (r := n) ⟨u,rfl⟩ f)
  have g := evRestart C b z (cut n x)
  rw [add_comm,← v] at g
  exact g

theorem evReplace (b : le l s) (e : ev C l a (P n) = num 0)
    (u : cut n x = cut n y) : ev C l a x = ev C l a y := by
  rw [evForget C b e x,evForget C b e y,u]

theorem evReplaceHalf (b : lt l s) (e : lt (num 0) a) (d : lt a (P (S l)))
    (u : cut l x = cut l y) : ev C (S l) a x = ev C (S l) a y := by
  have f : ¬ PowDiv (S l) a := by
    rw [← cutZero,smallCut d]
    exact fun h => lt_irrefl _ (h ▸ e)
  exact evReplace C (succ_le_of_lt b) (evHalf C b f (powDiv_pow.mpr (le_refl _))) u

theorem evDistrib (b : le l s) (a k x : M) :
    ev C l a (ev C l k (S x)) =
      ev C l (ev C l a (ev C l k x)) (ev C l a (S k)) := by
  rw [evStep C b k,evLd C b a]

theorem evCompose (b : le l s) (h : cut l (S u) = ev C l a (S k)) (x : M) :
    ev C l u x = ev C l a (ev C l k x) := by
  let R := fun z => ev C l u z = ev C l a (ev C l k z)
  have d : Definable R := by unfold R; small_def
  refine induction_on x d (by unfold R; rw [evZero,evZero,evZero]) ?_
  intro z ih
  unfold R at ih ⊢
  rw [evStep C b u,evDistrib C b,ih]
  exact evCongr C b rfl (h.trans (evSmall ..).symm)

theorem evComposeLow (b : le l s) (h : cut l (S u) = ev C l a (S k))
    (e : ev C l a (P n) = num 0) (small : le n l) (x : M) :
    ev C l u x = ev C l a (ev C n k x) := by
  rw [evCompose C b h]
  exact evReplace C b e ((evDown C (r := n) (l := l)
    small k x).trans
      (evSmall ..).symm)

#print axioms evCompose
end LTF.GROWTH.Small
