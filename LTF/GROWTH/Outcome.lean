import LTF.GROWTH.Unpacked

/-! The conclusion speaks about the complete accepting run at the
original input. The output in any other accepting run must agree. -/
namespace LTF.GROWTH.Program
open Laver.Arith (BForm PA)
open LTF.A.Model hiding slot
open LaverReflection (T F slot N each both arr someF less no everyLt eqn inc)
open Machine (verifier)
open Execution (Run)
variable {M : Type} [Ops M]

def test (e x c z : T) : F :=
  fun n => verifier.toForm.sub (Fin.cases (z n)
    (Fin.cases (c n) (Fin.cases (x n) (fun _ => e n))))

def result (e : T) : F :=
  both (each fun x => someF fun c => someF fun z => test e x c z)
    (someF fun k₀ => both (less (N 0) k₀) (each fun k => arr (no (less k k₀))
      (someF fun t => both (qAt k t) (everyLt (inc k) fun x =>
        someF fun c => someF fun z => both (less (inc c) t) (both (less z c)
          (both (test e x c z) (each fun d => each fun w =>
            arr (test e x d w) (eqn w z))))))))

def claim (s : T) : F :=
  each fun e => each fun r =>
    arr (bindsThree s (N (Unpacked.code verifier)) (LaverReflection.cons e (N 0)) r)
      (result e)

def domination (P : Transfer.Prf) := consequence claim P

theorem test_iff {n : Nat} (ρ : Fin n → M) (e x c z : T) :
    sat ρ (test e x c z n) ↔ Run (val ρ (e n)) (val ρ (x n)) (val ρ (c n)) (val ρ (z n)) := by
  rw [test,sat_sub]
  have env : (fun i : Fin 4 => val ρ
      (Fin.cases (z n) (Fin.cases (c n) (Fin.cases (x n) (fun _ : Fin 1 => e n))) i)) =
      ext (val ρ (z n)) (ext (val ρ (c n)) (ext (val ρ (x n))
        (ext (val ρ (e n)) Fin.elim0))) := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  rw [env]
  exact Execution.checked ..

variable [IsPA M]

theorem display (ρ : Fin 4 → M) (h : Unpacked.Complete verifier (ρ 1)) :
    sat ρ (result (slot 2) 4) := by
  apply (sat_and ..).mpr
  constructor
  · intro x
    obtain ⟨c,hc⟩ := h.totalAt x
    obtain ⟨z,_,hz⟩ := (Record.output ..).mp hc
    apply (sat_ex ..).mpr
    refine ⟨c,(sat_ex ..).mpr ⟨z,?_⟩⟩
    exact (test_iff (ext z (ext c (ext x ρ))) (slot 2) (slot 4) (slot 5) (slot 6)).mpr
      ((Execution.checked ..).mp hz)
  · obtain ⟨k₀,pos,step⟩ := Unpacked.sameOutput h
    apply (sat_ex ..).mpr
    refine ⟨k₀,(sat_and ..).mpr ⟨pos,?_⟩⟩
    intro k hk
    obtain ⟨t,firstAt,all⟩ := step k (le_of_not_lt hk)
    let σ := ext t (ext k (ext k₀ ρ))
    apply (sat_ex ..).mpr
    refine ⟨t,(sat_and ..).mpr ⟨(qAt_iff σ (slot 5) (slot 6)).mpr firstAt,?_⟩⟩
    intro x hx
    obtain ⟨c,z,bc,bz,run,same⟩ := all x (lt_succ.mp hx)
    let τ := ext z (ext c (ext x σ))
    apply (sat_ex ..).mpr
    refine ⟨c,(sat_ex ..).mpr ⟨z,(sat_and ..).mpr ⟨bc,(sat_and ..).mpr
      ⟨bz,(sat_and ..).mpr ⟨?_,?_⟩⟩⟩⟩⟩
    · exact (test_iff τ (slot 2) (slot 7) (slot 8) (slot 9)).mpr run
    · intro d w second
      exact same d w ((test_iff (ext w (ext d τ)) (slot 2) (slot 7) (slot 10) (slot 11)).mp second)

#print axioms test_iff
#print axioms display
end LTF.GROWTH.Program
