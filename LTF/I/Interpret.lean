import LTF.I.Table
import LTF.A.Henkin

/-! Interpret the two period certificates with the same assignment
in every model of PA. There is no standardness condition on the table
size, the shift, or the bound on the shift. -/
namespace LTF.I.Tables
open LTF.A.Model
open Laver.Arith (Term Form BForm cellF digitF smallF firstF distribF validF
  certF matrix sigma ltSentence PA)

variable {M : Type} [Ops M] {n : Nat}

theorem sat_cellF (ρ : Fin n → M) (d c a b x : Term n) :
    sat ρ (cellF d c a b x).toForm ↔
      Cell (val ρ d) (val ρ c) (val ρ a) (val ρ b) (val ρ x) := by
  simp only [cellF, digitF, BForm.toForm, sat_and, sat_ex, sat, val_lift, val, Cell, S]
  rfl

theorem sat_validF (ρ : Fin n → M) (d c : Term n) :
    sat ρ (validF d c).toForm ↔ Good (val ρ d) (val ρ c) := by
  simp only [validF, smallF, firstF, distribF, BForm.toForm, sat_and, sat_ex, sat,
    sat_cellF, val_lift, val, Good, S]
  rfl

theorem sat_mismatchF (ρ : Fin n → M) (d c j : Term n) :
    sat ρ (Period.mismatchF d c j).toForm ↔ Diff (val ρ d) (val ρ c) (val ρ j) := by
  simp only [Period.mismatchF, BForm.toForm, sat_and, sat_ex, sat, sat_cellF, val_lift,
    val, Diff]
  rfl

variable [IsPA M]

theorem sat_certificates
    (diff : ∀ {d c j : M}, lt (num 1) d → Good d c → lt j d →
      (Diff d c j ↔ ¬ Cell d c (num 1) j (num 0)))
    (ρ : Fin n → M) (k s c : Term n) :
    sat ρ (certF k s c).toForm ↔ sat ρ (Period.cyclicF k s c).toForm := by
  simp only [certF, Period.cyclicF, BForm.toForm, sat_and, sat, sat_validF,
    sat_cellF, sat_mismatchF, val_lift, val, ext_zero]
  have larger (hs : lt (num 0) (val ρ s)) :
      lt (num 1) (pow (num 2) (val ρ s)) := by
    simpa only [pow_zero] using pow_lt_pow_two hs
  constructor
  · rintro ⟨hs,hc,hg,hb,h⟩
    exact ⟨hs,hc,hg,hb,fun j hj hp =>
      (diff (larger hs) hg (lt_of_lt_of_le hj (le_of_not_lt hb))).mpr (h j hj hp)⟩
  · rintro ⟨hs,hc,hg,hb,h⟩
    exact ⟨hs,hc,hg,hb,fun j hj hp =>
      (diff (larger hs) hg (lt_of_lt_of_le hj (le_of_not_lt hb))).mp (h j hj hp)⟩

theorem period_of_diff
    (diff : ∀ {M : Type} [Ops M] [IsPA M] {d c j : M},
      lt (num 1) d → Good d c → lt j d →
        (Diff d c j ↔ ¬ Cell d c (num 1) j (num 0))) :
    PA (.iff ltSentence Period.cyclicSentence) := by
  apply completeness
  intro M ops pa
  rw [sat_iff, ltSentence, Period.cyclicSentence, sat, sat]
  apply forall_congr'
  intro k
  rw [sigma, Period.cyclicSigma, sat_ex, sat_ex]
  apply exists_congr
  intro s
  rw [sat_ex, sat_ex]
  apply exists_congr
  intro c
  exact sat_certificates diff (ext c (ext s (ext k Fin.elim0))) (.var 2) (.var 1) (.var 0)

end LTF.I.Tables
