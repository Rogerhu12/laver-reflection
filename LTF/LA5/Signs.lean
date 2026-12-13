import LTF.LA5.World

/-! Eliminate the dependence of a sparse sign diagram on the bottom
frame. The two masks, the assignment codes and every challenge remain
internal to the given PA model. -/
namespace LTF.LA5
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.F.Joint.Decode (signAt)
open LTF.G.UnitPA.Coded (sat_read)
open LaverReflection (T slot N each someF no both eitherF arr eqn iffF less)

set_option maxRecDepth 4096
set_option pp.proofs false
set_option maxHeartbeats 180000

variable {M : Type} [Ops M] {n : Nat}

variable [IsPA M]

private def V (ρ : Fin n → M) (x : T) := val ρ (x n)
private def Check (ρ : Fin n → M) (p : LaverReflection.F) := sat ρ (p n)

omit [IsPA M] in
private theorem yes (ρ : Fin n → M) (p q : LaverReflection.F) :
    Check ρ (both p q) ↔ Check ρ p ∧ Check ρ q := sat_and ρ (p n) (q n)
omit [IsPA M] in
private theorem arrow (ρ : Fin n → M) (p q : LaverReflection.F) :
    Check ρ (arr p q) ↔ (Check ρ p → Check ρ q) := Iff.rfl
omit [IsPA M] in
private theorem equivAt (ρ : Fin n → M) (p q : LaverReflection.F) :
    Check ρ (iffF p q) ↔ (Check ρ p ↔ Check ρ q) := sat_iff ρ (p n) (q n)
omit [IsPA M] in
private theorem negative (ρ : Fin n → M) (p : LaverReflection.F) :
    Check ρ (no p) ↔ ¬ Check ρ p := Iff.rfl
omit [IsPA M] in
private theorem allAt (ρ : Fin n → M) (p : T → LaverReflection.F) :
    Check ρ (each p) ↔ ∀ x, Check (ext x ρ) (p (slot n)) := Iff.rfl
omit [IsPA M] in
private theorem existAt (ρ : Fin n → M) (p : T → LaverReflection.F) :
    Check ρ (someF p) ↔ ∃ x, Check (ext x ρ) (p (slot n)) := sat_ex ρ (p (slot n) (n+1))
omit [IsPA M] in
private theorem eqAt (ρ : Fin n → M) (x y : T) :
    Check ρ (eqn x y) ↔ V ρ x = V ρ y := Iff.rfl
omit [IsPA M] in
private theorem ltAt (ρ : Fin n → M) (x y : T) :
    Check ρ (less x y) ↔ lt (V ρ x) (V ρ y) := Iff.rfl
private theorem getAt (ρ : Fin n → M) (x y z : T) :
    Check ρ (Signs.get x y z) ↔ Gets (V ρ x) (V ρ y) (V ρ z) := sat_read ρ (x n) (y n) (z n)
private theorem hitAt (ρ : Fin n → M) (x y z : T) :
    Check ρ (Signs.hit x y z) ↔ mark (V ρ x) (V ρ y) (V ρ z) := signAt ρ (x n) (y n) (z n)

private theorem universeAt (ρ : Fin n → M) (u i x : T) :
    Check ρ ((Signs.bottom u i).dom x) := domAt ρ u i x
private theorem unequal (ρ : Fin n → M) (u i x y : T) :
    ¬Check ρ ((Signs.bottom u i).same x y) := sameAt ρ u i x y
private theorem unrelated (ρ : Fin n → M) (u i x y : T) :
    ¬Check ρ ((Signs.bottom u i).mem x y) := memAt ρ u i x y

private theorem atomic8 (ρ : Fin 13 → M) (u i : T) :
    Check ρ (Signs.atomic (Signs.bottom u i) (slot 10) (slot 11) (slot 12)) ↔
      Atom (ρ 2) (ρ 1) (ρ 0) := by
  simp only [Signs.atomic,Signs.value,eitherF,allAt,existAt,yes,negative,arrow,eqAt,equivAt,
    getAt,hitAt,unequal,unrelated] <;> rfl

private theorem connectives8 (ρ : Fin 13 → M) :
    Check ρ (Signs.propositional (slot 9) (slot 10) (slot 11) (slot 12)) ↔
      Connectives (ρ 3) (ρ 2) (ρ 1) (ρ 0) := by
  simp only [Signs.propositional,allAt,yes,negative,arrow,eqAt,equivAt,hitAt] <;> rfl

private theorem binder8 (ρ : Fin 13 → M) (u i : T) :
    Check ρ (Signs.binder (Signs.bottom u i) (slot 8) (slot 9) (slot 10) (slot 11) (slot 12)) ↔
      Binder (ρ 4) (ρ 3) (ρ 2) (ρ 1) (ρ 0) := by
  simp only [Signs.binder,Signs.update,Signs.value,eitherF,allAt,existAt,yes,negative,arrow,
    eqAt,ltAt,hitAt,getAt,universeAt,true_and,true_implies] <;> rfl

theorem atTruth (ρ : Fin 8 → M) (u i : T) :
    sat ρ (Signs.positive (Signs.bottom u i) (slot 6) (slot 7) 8) ↔
      Positive (ρ 1) (ρ 0) := by
  change Check ρ (Signs.positive (Signs.bottom u i) (slot 6) (slot 7)) ↔ _
  simp only [Signs.positive,allAt,existAt,yes,arrow,hitAt,atomic8,connectives8,binder8]
  <;> rfl

private theorem atomic13 (ρ : Fin 18 → M) (u i : T) :
    Check ρ (Signs.atomic (Signs.bottom u i) (slot 15) (slot 16) (slot 17)) ↔
      Atom (ρ 2) (ρ 1) (ρ 0) := by
  simp only [Signs.atomic,Signs.value,eitherF,allAt,existAt,yes,negative,arrow,eqAt,equivAt,
    getAt,hitAt,unequal,unrelated] <;> rfl

private theorem connectives13 (ρ : Fin 18 → M) :
    Check ρ (Signs.propositional (slot 14) (slot 15) (slot 16) (slot 17)) ↔
      Connectives (ρ 3) (ρ 2) (ρ 1) (ρ 0) := by
  simp only [Signs.propositional,allAt,yes,negative,arrow,eqAt,equivAt,hitAt] <;> rfl

private theorem binder13 (ρ : Fin 18 → M) (u i : T) :
    Check ρ (Signs.binder (Signs.bottom u i) (slot 13) (slot 14) (slot 15) (slot 16) (slot 17)) ↔
      Binder (ρ 4) (ρ 3) (ρ 2) (ρ 1) (ρ 0) := by
  simp only [Signs.binder,Signs.update,Signs.value,eitherF,allAt,existAt,yes,negative,arrow,
    eqAt,ltAt,hitAt,getAt,universeAt,true_and,true_implies] <;> rfl

theorem atResidual (ρ : Fin 13 → M) (u i : T) :
    sat ρ (Signs.positive (Signs.bottom u i) (slot 10) (slot 12) 13) ↔
      Positive (ρ 2) (ρ 0) := by
  change Check ρ (Signs.positive (Signs.bottom u i) (slot 10) (slot 12)) ↔ _
  simp only [Signs.positive,allAt,existAt,yes,arrow,hitAt,atomic13,connectives13,binder13]
  <;> rfl

theorem fromTruth (ρ : Fin 7 → M) (h : sat ρ Signs.truth) (v : M) :
    Positive (ρ 0) v :=
  (atTruth (ext v ρ) (slot 4) (slot 3)).mp
    (h v (assigned (ext v ρ) (slot 4) (slot 3) (slot 7)))

end LTF.LA5
