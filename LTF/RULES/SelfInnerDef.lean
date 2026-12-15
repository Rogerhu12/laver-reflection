import LTF.RULES.SelfInnerCode
import LTF.H6.Tower
import LTF.A.HoldsCollection

/-! Definability wrappers for the corrected mask predicates. -/
namespace LTF.RULES.SelfInner
open Laver.Arith
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M] {n : Nat}
variable {h b p s c e : (Fin n → M) → M}

theorem maskDef (w : Form 4) (dh : DT h) (db : DT b) (dp : DT p) (ds : DT s) :
    DP (fun ρ => Mask (Tower.names (h ρ)) (Choice.chart w) (b ρ) (p ρ) (s ρ)) := by
  let σ : (Fin n → M) → Fin 4 → M :=
    fun ρ => ext (h ρ) (ext (b ρ) (ext (p ρ) (ext (s ρ) Fin.elim0)))
  have spec : (fun ρ => Mask (Tower.names (h ρ)) (Choice.chart w) (b ρ) (p ρ) (s ρ)) =
      (fun ρ => sat (σ ρ) (maskF w (.var 0) (.var 1) (.var 2) (.var 3))) :=
    funext fun ρ => propext (sat_mask (σ ρ) w (.var 0) (.var 1) (.var 2) (.var 3)).symm
  rw [spec]
  apply Cutoff.dp_sat
  intro i
  match i with
  | ⟨0,_⟩ => exact dh
  | ⟨1,_⟩ => exact db
  | ⟨2,_⟩ => exact dp
  | ⟨3,_⟩ => exact ds

theorem positiveDef (w : Form 4) (dh : DT h) (dc : DT c) (de : DT e) :
    DP (fun ρ => Positive (Tower.names (h ρ)) (Choice.chart w) (c ρ) (e ρ)) := by
  let σ : (Fin n → M) → Fin 3 → M :=
    fun ρ => ext (h ρ) (ext (c ρ) (ext (e ρ) Fin.elim0))
  have spec : (fun ρ => Positive (Tower.names (h ρ)) (Choice.chart w) (c ρ) (e ρ)) =
      (fun ρ => sat (σ ρ) (positiveF w (.var 0) (.var 1) (.var 2))) :=
    funext fun ρ => propext (sat_positive (σ ρ) w (.var 0) (.var 1) (.var 2)).symm
  rw [spec]
  apply Cutoff.dp_sat
  intro i
  match i with
  | ⟨0,_⟩ => exact dh
  | ⟨1,_⟩ => exact dc
  | ⟨2,_⟩ => exact de

theorem negativeDef (w : Form 4) (dh : DT h) (dc : DT c) (de : DT e) :
    DP (fun ρ => Negative (Tower.names (h ρ)) (Choice.chart w) (c ρ) (e ρ)) := by
  let σ : (Fin n → M) → Fin 3 → M :=
    fun ρ => ext (h ρ) (ext (c ρ) (ext (e ρ) Fin.elim0))
  have spec : (fun ρ => Negative (Tower.names (h ρ)) (Choice.chart w) (c ρ) (e ρ)) =
      (fun ρ => sat (σ ρ) (negF w (.var 0) (.var 1) (.var 2))) :=
    funext fun ρ => propext (sat_neg (σ ρ) w (.var 0) (.var 1) (.var 2)).symm
  rw [spec]
  apply Cutoff.dp_sat
  intro i
  match i with
  | ⟨0,_⟩ => exact dh
  | ⟨1,_⟩ => exact dc
  | ⟨2,_⟩ => exact de


theorem admittedDef (dh : DT h) (de : DT e) :
    DP (fun ρ => Assignment.Admissible (Tower.names (h ρ)) (e ρ)) := by
  let σ : (Fin n → M) → Fin 2 → M :=
    fun ρ => ext (h ρ) (ext (e ρ) Fin.elim0)
  have spec : (fun ρ => Assignment.Admissible (Tower.names (h ρ)) (e ρ)) =
      (fun ρ => sat (σ ρ) (Choice.assignedF (.var 0) (.var 1))) :=
    funext fun ρ => propext (Choice.sat_assigned (σ ρ) (.var 0) (.var 1)).symm
  rw [spec]
  apply Cutoff.dp_sat
  intro i
  match i with
  | ⟨0,_⟩ => exact dh
  | ⟨1,_⟩ => exact de


theorem forcesTrueDef (dp : DT p) (ds : DT s) (dc : DT c) (de : DT e) :
    DP (fun ρ => Forces (p ρ) (s ρ) (c ρ) (e ρ) True) := by
  let σ : (Fin n → M) → Fin 4 → M :=
    fun ρ => ext (p ρ) (ext (s ρ) (ext (c ρ) (ext (e ρ) Fin.elim0)))
  have spec : (fun ρ => Forces (p ρ) (s ρ) (c ρ) (e ρ) True) =
      (fun ρ => sat (σ ρ) (forcesF (.var 0) (.var 1) (.var 2) (.var 3) true)) :=
    funext fun ρ => propext
      (sat_forcesTrue (σ ρ) (.var 0) (.var 1) (.var 2) (.var 3)).symm
  rw [spec]
  apply Cutoff.dp_sat
  intro i
  match i with
  | ⟨0,_⟩ => exact dp
  | ⟨1,_⟩ => exact ds
  | ⟨2,_⟩ => exact dc
  | ⟨3,_⟩ => exact de

#print axioms maskDef
#print axioms positiveDef
end LTF.RULES.SelfInner
