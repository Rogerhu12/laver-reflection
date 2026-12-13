import LTF.LA5.Atoms
import LTF.LA5.Logic
import LTF.LA5.Quantifiers

/-! Eliminate the dependence of a sparse sign diagram on the bottom
frame. The two masks, the assignment codes and every challenge remain
internal to the given PA model. -/
namespace LTF.LA5.SignRules
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.F.Joint.Decode (signAt)
open LTF.G.UnitPA.Coded (sat_read)
open LaverReflection (T slot N each someF no both eitherF arr eqn iffF less)

set_option maxRecDepth 4096
set_option pp.proofs false
set_option maxHeartbeats 90000

variable {M : Type} [Ops M] {n : Nat}

variable [IsPA M]


theorem positive8 (ρ : Fin 8 → M) {w : Signs.World} (hw : Flat (M := M) w) :
    Check ρ (Signs.positive w (slot 6) (slot 7)) ↔ Positive (ρ 1) (ρ 0) := by
  simp only [Signs.positive,allAt,existAt,yes,arrow,hitAt]
  unfold Positive Diagram
  apply forall_congr'
  intro b
  apply exists_congr
  intro p
  apply exists_congr
  intro s
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  apply forall_congr'
  intro c
  apply forall_congr'
  intro v
  let σ := ext v (ext c (ext s (ext p (ext b ρ))))
  exact imp_congr Iff.rfl
    (and_congr (atomic8 hw σ) (and_congr (connectives8 σ) (binder8 hw σ)))

theorem positive13 (ρ : Fin 13 → M) {w : Signs.World} (hw : Flat (M := M) w) :
    Check ρ (Signs.positive w (slot 10) (slot 12)) ↔ Positive (ρ 2) (ρ 0) := by
  simp only [Signs.positive,allAt,existAt,yes,arrow,hitAt]
  unfold Positive Diagram
  apply forall_congr'
  intro b
  apply exists_congr
  intro p
  apply exists_congr
  intro s
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  apply forall_congr'
  intro c
  apply forall_congr'
  intro v
  let σ := ext v (ext c (ext s (ext p (ext b ρ))))
  exact imp_congr Iff.rfl
    (and_congr (atomic13 hw σ) (and_congr (connectives13 σ) (binder13 hw σ)))

omit [IsPA M] in
theorem holdsAt (ρ : Fin 7 → M) (w : Signs.World) (h : Check ρ (Signs.holds w (slot 6))) (v : M)
    (hv : Check (ext v ρ) (Signs.assignment w (slot 7))) :
    Check (ext v ρ) (Signs.positive w (slot 6) (slot 7)) := by
  simp only [Signs.holds,allAt,arrow] at h
  exact h v hv

omit [IsPA M] in
theorem checkAt (ρ : Fin n → M) (f : LaverReflection.F) :
    sat ρ (f n) ↔ Check ρ f := Iff.rfl

end LTF.LA5.SignRules
