import LTF.CHOICE.TapeMasterOrbit

namespace LTF.CHOICE.Orbit
open G A.Model DESCENT TOP3.Separator Collapse
variable {M X Z : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d m : M} (O : Orbit w k d)
open Lift Lift.Iteration

structure Interval (f : O.Layer d) (i : M) where
  low : lt (S i) d
  P : Poset (O.rel d)
  Q : Poset (O.rel d)
  cut : Lift.Projection P.order Q.order
  image : P.Cond → Q.Cond
  first : Reports (O.rel d) f (O.levelIn (lt_trans (lt_succ_self i) low) (le_refl _)) P
  second : Reports (O.rel d) f (O.levelIn low (le_refl _)) Q
  trim : ∀ t : Q.Cond, Stock.Trim (O.rel d)
    (O.levelIn (lt_trans (lt_succ_self i) low) (le_refl _)) t.val (cut.down t).val
  act : ∀ p : P.Cond, Reads w.mem O.f p.val.val (image p).val.val

variable {f : O.Layer d}

def Interval.Master {O : Orbit w k d} {f : O.Layer d} {i : M} (R : O.Interval f i) :=
  ∃ q, Lift.Aligned R.cut R.image q

theorem atPoint {i : M} (l : lt i d) (x : O.Layer d) :
    (O.masterData f).level i x ↔ x = O.levelIn l (le_refl _) := by
  have t := O.value i (le_of_lt l)
  refine ⟨fun e => Subtype.ext (single O.run e t),?_⟩
  rintro rfl
  exact t

theorem recognizes {i : M} (R : O.Interval f i) :
    (O.masterData f).master i ↔ R.Master := by
  apply Lift.Indexed.Data.test (d := O.masterData f) (O.layerBase (le_refl d)).toSets
    (O.atPoint (lt_trans (lt_succ_self i) R.low)) (O.atPoint R.low)
    R.first R.second R.cut R.image R.trim
  intro p y
  refine ⟨fun h => Subtype.ext (single O.E.maps (R.act p) h),?_⟩
  rintro rfl
  exact R.act p

theorem masters (R : ∀ i, le i (S m) → O.Interval f i)
    (zero : (R _ (zero_le _)).Master)
    (step : ∀ i (l : le i m), (R i (le_of_lt (lt_succ.mpr l))).Master →
      (R (S i) (succ_le_of_lt (lt_succ.mpr l))).Master) :
    (R (S m) (le_refl _)).Master := by
  let P := fun i => le i (S m) → (O.masterData f).master i
  have dp : Definable P := by
    unfold P Definable
    apply dp_imp
    · unfold le S
      definable
    exact app₁ (O.masterCoded f).masterDef (dt_var 0)
  apply (O.recognizes (R (S m) (le_refl _))).mp
  suffices P (S m) from this (le_refl _)
  apply induction_on _ dp
  · intro l
    exact (O.recognizes (R _ l)).mpr zero
  intro i ih l
  have a := lt_of_lt_of_le (lt_succ_self i) l
  exact (O.recognizes (R _ l)).mpr (step i (lt_succ.mp a)
    ((O.recognizes (R _ (le_of_lt a))).mp (ih (le_of_lt a))))

#print axioms masters
end LTF.CHOICE.Orbit
