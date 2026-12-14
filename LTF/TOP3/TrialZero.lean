import LTF.TOP3.TrialCap

/-! T3-R. The first positive table level already decides the
zero-exponent period query. Its entire row-major table code is
strictly smaller than the fixed additive allowance of the trial. -/
namespace LTF.TOP3.High
open Laver.Arith LTF.A.Model
open LTF.H6.Special (Instance)
open LTF.D.Internal.Supply (tableOK)
variable {M : Type} [Ops M] [IsPA M] {s c k u : M} {ρ : Fin 3 → M}

theorem matrixZero (f : Trial.Table s c) :
    sat (ext c (ext s (ext (num 0) Fin.elim0))) matrix.toForm := by
  have tab : sat (ext c (ext s (ext (num 0) Fin.elim0))) (tableOK (.var 1) (.var 0)) :=
    (Trial.tableAt ..).mpr f
  simp only [tableOK,sat_and] at tab
  simp only [matrix,certF,BForm.toForm,sat_and]
  refine ⟨tab.1,tab.2.2.1,tab.2.2.2,not_lt_of_le (pow_le_pow_two (zero_le s)),?_⟩
  intro j hj pos
  change lt j (pow (num 2) (num 0)) at hj
  rw [pow_zero,numeral 0] at hj
  exact (not_lt_of_le (lt_succ.mp hj) pos).elim

theorem smallZero (f : Trial.Table s c) :
    ∃ d : M, lt d (num 323) ∧
      sat (ext d (ext (num 1) (ext (num 0) Fin.elim0))) matrix.toForm := by
  have pos : lt (num 0) s := by
    rw [Trial.Table,tableOK,sat_and] at f
    exact f.1
  obtain ⟨d,g⟩ := Trial.tableBelow f pos
  rw [← numeral 0] at g
  refine ⟨d,?_,matrixZero g⟩
  simp only [Trial.Table,tableOK,sat_and] at g
  have eq : pow (S (pow (num 2) (num 1))) (mul (pow (num 2) (num 1)) (pow (num 2) (num 1)))
      = (num 81 : M) := by
    rw [S,← num_pow,← num_add,← num_mul,← num_pow]
    <;> rfl
  have b : lt d (num 81) := by rw [← eq]; exact g.2.2.1
  exact lt_trans b (num_lt.mpr (by decide))

theorem noZero (h : Host ρ) (first : Instance (ρ 2) (ρ 1) u)
    (fixed : Instance (num A.sigmaBlock.code) (pair (num 0) (num 0)) u) :
    False := by
  obtain ⟨r,hf⟩ := Host.failedAtCount ρ h
  obtain ⟨η,checked,hr,_,b⟩ := SUPPLY.Numeric.firstColumnLarge ρ r _ hf
  obtain ⟨rest,code,cap⟩ := F.Joint.Decode.cap η checked
  have low : le (num 323) (val ρ H6.Time.count) :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  have large : lt (num 323) (η 26) := lt_trans (lt_of_le_of_lt low b) cap
  obtain ⟨d,small,q⟩ := smallZero (Trial.lastAction η checked).1
  exact excludeMatrix first fixed hf rest (hr.symm.trans code)
    (lt_trans (num_lt.mpr (by decide : 1 < 323)) large) (lt_trans small large) q

#print axioms noZero
end LTF.TOP3.High
