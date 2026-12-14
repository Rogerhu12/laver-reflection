import LTF.RULES.RankTailLive
import LTF.A.HoldsCollection

/-! Definability of the actual finite strict-tail clauses.
The logical family is the concrete CheckedTables.Family. All
coordinates of a slice, source formula, and assignment remain
internal variables; no formula-standardness assumption is used. -/
namespace LTF.RULES.RankTail
open Laver.Arith
open LTF.A.Model LTF.H6
open Choice (chart)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}
variable {b p s e c r u k t i a x z : (Fin n → M) → M}

private theorem liftDT {f : (Fin n → M) → M} (d : DT f) :
    DT (fun ρ : Fin (n+1) → M => f (fun j => ρ j.succ)) := by
  obtain ⟨parameters,repr⟩ := d
  refine ⟨parameters,fun ρ covered => ?_⟩
  obtain ⟨term,reads⟩ := repr ρ covered
  refine ⟨term.lift,fun η => ?_⟩
  change val (ext (η 0) (join ρ (fun j => η j.succ))) term.lift = _
  rw [val_lift,reads]

private theorem compatibleDef (dp : DT p) (ds : DT s) (dk : DT k)
    (de : DT e) (dt : DT t) :
    DP (fun ρ => Free.Compatible (p ρ) (s ρ) (k ρ) (e ρ) (t ρ)) := by
  let σ : (Fin n → M) → Fin 5 → M :=
    fun ρ => ext (p ρ) (ext (s ρ) (ext (k ρ) (ext (e ρ) (ext (t ρ) Fin.elim0))))
  have spec : (fun ρ => Free.Compatible (p ρ) (s ρ) (k ρ) (e ρ) (t ρ)) =
      (fun ρ => sat (σ ρ) (Free.compatibleF (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))) :=
    funext fun ρ => propext
      (Free.sat_compatible (σ ρ) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).symm
  rw [spec]
  apply Cutoff.dp_sat
  intro j
  match j with
  | ⟨0,_⟩ => exact dp
  | ⟨1,_⟩ => exact ds
  | ⟨2,_⟩ => exact dk
  | ⟨3,_⟩ => exact de
  | ⟨4,_⟩ => exact dt

theorem familyDef (dp : DT p) (ds : DT s) (de : DT e) (dk : DT k) (dt : DT t) :
    DP (fun ρ => CheckedTables.Family (p ρ) (s ρ) (e ρ) (k ρ) (t ρ)) := by
  unfold CheckedTables.Family
  exact dp_and (compatibleDef dp ds dk de dt)
    (dp_and (app₂ CheckedTables.instDefined dk dt)
      (dp_and (app₂ CheckedRules.defined dk dt)
        (dp_and (app₂ CheckedTables.equalityDefined dk dt)
          (dp_and (app₂ CheckedTables.selfDefined dk dt)
            (app₂ CheckedTables.reflexiveDefined dk dt)))))

theorem localTrueDef (dp : DT p) (ds : DT s) (dc : DT c) (de : DT e) :
    DP (fun ρ => LocalForces (p ρ) (s ρ) (c ρ) (e ρ) True) := by
  simp only [LocalForces,iff_true]
  apply dp_all
  exact dp_imp
    (familyDef (liftDT dp) (liftDT ds) (liftDT de)
      (dt_add (liftDT dc) (dt_const (num 1))) (dt_var 0))
    (dp_bit (dt_var 0) (liftDT dc))

theorem localFalseDef (dp : DT p) (ds : DT s) (dc : DT c) (de : DT e) :
    DP (fun ρ => LocalForces (p ρ) (s ρ) (c ρ) (e ρ) False) := by
  simp only [LocalForces,iff_false]
  apply dp_all
  exact dp_imp
    (familyDef (liftDT dp) (liftDT ds) (liftDT de)
      (dt_add (liftDT dc) (dt_const (num 1))) (dt_var 0))
    (dp_not (dp_bit (dt_var 0) (liftDT dc)))

theorem lowerFamilyDef (dr : DT r) (dc : DT c) :
    DP (fun ρ => RankSlice.Family (r ρ) (c ρ)) := by
  unfold RankSlice.Family
  apply dp_and (app₁ NormImages.wfDefined dc)
  apply dp_ex
  exact dp_and (app₂ KeyDegree.defined (liftDT dc) (dt_var 0))
    (dp_lt (dt_var 0) (liftDT dr))

theorem sliceDef (dp : DT p) (dr : DT r) (du : DT u) :
    DP (fun ρ => RankSlice.Slice (p ρ) (r ρ) (u ρ)) := by
  unfold RankSlice.Slice
  apply dp_all
  apply dp_all
  exact dp_iff
    (dp_mark (liftDT (liftDT du)) (dt_var 1) (dt_var 0))
    (dp_and (dp_mark (liftDT (liftDT dp)) (dt_var 1) (dt_var 0))
      (lowerFamilyDef (liftDT (liftDT dr)) (dt_var 1)))

theorem tailTrueDef (dp : DT p) (ds : DT s) (dr : DT r) (dc : DT c) (de : DT e) :
    DP (fun ρ => TailForces (p ρ) (s ρ) (r ρ) (c ρ) (e ρ) True) := by
  unfold TailForces
  apply dp_ex
  apply dp_ex
  exact dp_and (sliceDef (liftDT (liftDT dp)) (liftDT (liftDT dr)) (dt_var 1))
    (dp_and (sliceDef (liftDT (liftDT ds)) (liftDT (liftDT dr)) (dt_var 0))
      (localTrueDef (dt_var 1) (dt_var 0) (liftDT (liftDT dc)) (liftDT (liftDT de))))

theorem tailFalseDef (dp : DT p) (ds : DT s) (dr : DT r) (dc : DT c) (de : DT e) :
    DP (fun ρ => TailForces (p ρ) (s ρ) (r ρ) (c ρ) (e ρ) False) := by
  unfold TailForces
  apply dp_ex
  apply dp_ex
  exact dp_and (sliceDef (liftDT (liftDT dp)) (liftDT (liftDT dr)) (dt_var 1))
    (dp_and (sliceDef (liftDT (liftDT ds)) (liftDT (liftDT dr)) (dt_var 0))
      (localFalseDef (dt_var 1) (dt_var 0) (liftDT (liftDT dc)) (liftDT (liftDT de))))

private theorem atomsDef (dp : DT p) (ds : DT s) (dc : DT c) (de : DT e) :
    DP (fun ρ => Free.Atoms (p ρ) (s ρ) (c ρ) (e ρ)) := by
  let σ : (Fin n → M) → Fin 4 → M :=
    fun ρ => ext (p ρ) (ext (s ρ) (ext (c ρ) (ext (e ρ) Fin.elim0)))
  have spec : (fun ρ => Free.Atoms (p ρ) (s ρ) (c ρ) (e ρ)) =
      (fun ρ => sat (σ ρ) (Free.atomsF (.var 0) (.var 1) (.var 2) (.var 3))) :=
    funext fun ρ => propext (Free.sat_atoms (σ ρ) (.var 0) (.var 1) (.var 2) (.var 3)).symm
  rw [spec]
  apply Cutoff.dp_sat
  intro j
  match j with
  | ⟨0,_⟩ => exact dp
  | ⟨1,_⟩ => exact ds
  | ⟨2,_⟩ => exact dc
  | ⟨3,_⟩ => exact de

theorem nextDef (de : DT e) (di : DT i) (dx : DT x) (dz : DT z) :
    DP (fun ρ => Choice.Next (e ρ) (i ρ) (x ρ) (z ρ)) := by
  let σ : (Fin n → M) → Fin 4 → M :=
    fun ρ => ext (e ρ) (ext (i ρ) (ext (x ρ) (ext (z ρ) Fin.elim0)))
  have spec : (fun ρ => Choice.Next (e ρ) (i ρ) (x ρ) (z ρ)) =
      (fun ρ => sat (σ ρ) (Choice.nextF (.var 0) (.var 1) (.var 2) (.var 3))) :=
    funext fun ρ => propext (Choice.sat_next (σ ρ) (.var 0) (.var 1) (.var 2) (.var 3)).symm
  rw [spec]
  apply Cutoff.dp_sat
  intro j
  match j with
  | ⟨0,_⟩ => exact de
  | ⟨1,_⟩ => exact di
  | ⟨2,_⟩ => exact dx
  | ⟨3,_⟩ => exact dz

theorem selectorDef (di : DT i) (da : DT a) (de : DT e) (dx : DT x) :
    DP (fun ρ => chart selector (i ρ) (a ρ) (e ρ) (x ρ)) := by
  let σ : (Fin n → M) → Fin 4 → M :=
    fun ρ => ext (i ρ) (ext (a ρ) (ext (e ρ) (ext (x ρ) Fin.elim0)))
  have spec : (fun ρ => chart selector (i ρ) (a ρ) (e ρ) (x ρ)) =
      (fun ρ => sat (σ ρ) (Choice.chooseF selector (.var 0) (.var 1) (.var 2) (.var 3))) :=
    funext fun ρ => propext
      (Choice.sat_choose (σ ρ) selector (.var 0) (.var 1) (.var 2) (.var 3)).symm
  rw [spec]
  apply Cutoff.dp_sat
  intro j
  match j with
  | ⟨0,_⟩ => exact di
  | ⟨1,_⟩ => exact da
  | ⟨2,_⟩ => exact de
  | ⟨3,_⟩ => exact dx

private theorem leafDefined : Definable (Free.Leaf (M := M)) := by
  unfold Definable Free.Leaf Diagonal.atom
  repeat' first
    | apply dp_eq
    | apply dp_or
    | apply dp_ex
    | apply dt_pair
    | apply dt_const
    | apply dt_var

theorem maskUniform (h : M) :
    Definable₄ (fun b p s _ => Mask h b p s) := by
  unfold Definable₄ Mask Row Binders Diagonal.atom
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply app₁ leafDefined
    | apply atomsDef
    | apply tailTrueDef
    | apply tailFalseDef
    | apply app₂ KeyDegree.defined
    | apply nextDef
    | apply selectorDef
    | apply app₁ (Tower.defined h)
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem maskDef (h : M) (db : DT b) (dp : DT p) (ds : DT s) :
    DP (fun ρ => Mask h (b ρ) (p ρ) (s ρ)) :=
  app₄ (R := fun b p s (_ : M) => Mask h b p s) (maskUniform h) db dp ds (dt_const (num 0))

#print axioms familyDef
#print axioms tailTrueDef
#print axioms tailFalseDef
#print axioms maskDef
end LTF.RULES.RankTail
