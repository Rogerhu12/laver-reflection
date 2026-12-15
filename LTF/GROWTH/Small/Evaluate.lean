import LTF.GROWTH.Small.Project

/-! Row calculations at projected levels. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem evBound (r a i : M) : lt (ev C r a i) (P r) := cutBound ..

theorem evZero (r a : M) : ev C r a (num 0) = num 0 := by
  rw [ev,C.table.zero,smallCut (two_pow_pos _)]

theorem resCut (a : M) : C.res a = cut s a := (C.rem a).unique (remCut ..)

theorem evOne (b : le r s) (a : M) : ev C r a (num 1) = cut r (S a) := by
  change cut r (C.op a (num 1)) = _
  rw [C.one,resCut,cutCut b]

theorem evUnit (b : le r s) (x : M) : ev C r (num 0) x = cut r x := by
  change cut r (C.op (num 0) x) = _
  rw [C.unit_all,resCut,cutCut b]

theorem evFix (b : le r s) (h : PowDiv r a) (x : M) : ev C r a x = cut r x :=
  (evCongr C b ((cutZero ..).mpr h |>.trans (smallCut (two_pow_pos r)).symm)
    (x := a) (u := x) rfl).trans (evUnit C b x)

theorem evPeriodic (b : le r s) (h : PowDiv r x) (a : M) : ev C r a x = num 0 :=
  (evCongr C b (x := a) rfl ((cutZero ..).mpr h |>.trans (smallCut (two_pow_pos r)).symm)).trans
    (evZero ..)

theorem evStep (b : le r s) (a x : M) :
    ev C r a (S x) = ev C r (ev C r a x) (S a) := by
  unfold ev
  rw [C.table.step]
  exact evCongr C b (cutCut (le_refl r) _).symm rfl

theorem evStepEq (b : le r s) (a x y : M) (e : ev C r a x = ev C r a y) :
    ev C r a (S x) = ev C r a (S y) := by rw [evStep C b,evStep C b a y,e]

theorem evRestart (b : le r s) (h : ev C r a x = num 0) (z : M) :
    ev C r a (add x z) = ev C r a z := by
  have e := advance (ev C r a) (definableEv ..) (evStepEq C b a)
    (h.trans (evZero C r a).symm) z
  rwa [zero_add] at e

theorem evPeriod (b : le r s) (a : M) :
    ∃ i, le i r ∧ (∀ x, ev C r a x = num 0 ↔ PowDiv i x) ∧
      le (add (cut r a) (P i)) (P r) := by
  obtain ⟨i,t,h⟩ := orbit (ev C r a) (definableEv ..)
    (evZero ..) (evPeriodic C b (powDiv_pow.mpr (le_refl _)) a) (evStepEq C b a)
  refine ⟨i,t,h,short_orbit _ (definableEv ..) (cutBound ..) t h ?_ ?_ (evBound C r a)⟩
  · intro x p
    rw [evStep C b] at p ⊢
    have q := (evRise C b (ev C r a x) (S a)).resolve_left p
    rwa [smallCut (evBound ..)] at q
  · exact fun x nz => (evRise C b a x).resolve_left nz

theorem evDiv (b : le r s) (x : M) :
    ev C r a x = num 0 ↔ le r (J C a (val2 s x)) := by
  rw [ev,cutZero,← val2_spec b,C.table.action_spec]

theorem evPow (b : le r s) (h : le i s) (a : M) :
    ev C r a (P i) = num 0 ↔ le r (J C a i) := by
  rw [evDiv C b,val2_pow h]

#print axioms evPeriod
end LTF.GROWTH.Small
