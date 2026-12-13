import LTF.E.OrbitAction

/-! The predicate used by a cell is the unsaturated part of the
action. The missing value of a saturated entry is the table level. -/
namespace LTF.E.Coded.PAQuery
open LTF.A.Model

variable {R : Type} [Ops R] [IsPA R] {s M : R}

namespace Table
variable (T : Table s M)

theorem graph {q : R} (hq : lt q (pow (num 2) s)) (i j : R) :
    Act s M q i j ↔ lt i s ∧ lt j s ∧ T.action q i = j := by
  let x := T.star q (pow (num 2) i)
  constructor
  · rintro ⟨hi,z,e,hj,a,b⟩
    have eq : x = z := (T.star_def hq (pow_lt_pow_two hi) _).mp e
    subst z
    have l : le j (val2 s x) := (val2_spec (le_of_lt hj) x).mpr a
    have u : ¬ lt j (val2 s x) :=
      fun h => b ((val2_spec (succ_le_of_lt hj) x).mp (succ_le_of_lt h))
    exact ⟨hi,hj,le_antisymm (le_of_not_lt u) l⟩
  · rintro ⟨hi,hj,e⟩
    change val2 s x = j at e
    refine ⟨hi,x,(T.star_def hq (pow_lt_pow_two hi) _).mpr rfl,hj,
      (val2_spec (le_of_lt hj) x).mp (.inr e.symm),?_⟩
    intro bad
    have u := (val2_spec (succ_le_of_lt hj) x).mpr bad
    rw [e] at u
    exact not_lt_of_le u (lt_succ_self j)

theorem atZero {i : R} (hi : le i s) : T.action (num 0) i = i := by
  unfold action
  rcases hi with h|rfl
  · rw [T.unit (pow_lt_pow_two h)]
    exact val2_pow (le_of_lt h)
  · rw [T.period]
    exact le_antisymm (val2_bound ..) ((val2_spec (le_refl _) _).mpr (powDiv_zero _))

noncomputable def laws : ActionLaws s M where
  act := T.action
  star := T.star
  act_def := T.graph
  star_def := T.star_def
  star_lt := T.star_lt
  act_mono := T.act_mono
  act_strict := T.act_strict
  act_ge := T.act_ge
  act_zero := T.atZero
  act_intertwine := T.act_intertwine
  fix_lift := T.fix_lift

end Table
open D.Internal (Window)
open D.Internal.Supply (Fields tableOK)
open Laver.Arith (Form Term)

theorem table_of_check {n : Nat} (σ : Fin n → R) (f : Fields n)
    (h : sat σ f.checked) : Checked.Spec (val σ f.w.s) (val σ f.w.M) := by
  rw [Fields.checked,sat_and,Fields.common,sat_and] at h
  have t := h.1.2
  simp only [Fields.facts,sat_and] at t
  have u := t.2.1
  simp only [tableOK,sat_and] at u
  exact Checked.sat_cert σ f.w.s f.w.M u.2.1 u.2.2.2

theorem row_bound {n : Nat} (σ : Fin n → R) (f : Fields n)
    (h : sat σ f.checked) : lt (val σ f.w.P) (pow (num 2) (val σ f.w.s)) := by
  have t := ((sat_and ..).mp h).2
  simp only [Window.result,sat_and] at t
  exact ((sat_and ..).mp t.2.2.1).1

end LTF.E.Coded.PAQuery
