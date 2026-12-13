import LTF.LA5.World

/-! Satisfaction rules for the formula builders and the three laws of the fixed bottom frames. -/
namespace LTF.LA5.SignRules
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.F.Joint.Decode (signAt)
open LTF.G.UnitPA.Coded (sat_read)
open LaverReflection (T slot N each someF no both eitherF arr eqn iffF less)

set_option maxRecDepth 4096
set_option pp.proofs false
set_option maxHeartbeats 70000

variable {M : Type} [Ops M] {n : Nat}

variable [IsPA M]

def V (ρ : Fin n → M) (x : T) := val ρ (x n)
def Check (ρ : Fin n → M) (p : LaverReflection.F) := sat ρ (p n)

omit [IsPA M] in
theorem yes (ρ : Fin n → M) (p q : LaverReflection.F) :
    Check ρ (both p q) ↔ Check ρ p ∧ Check ρ q := sat_and ρ (p n) (q n)
omit [IsPA M] in
theorem arrow (ρ : Fin n → M) (p q : LaverReflection.F) :
    Check ρ (arr p q) ↔ (Check ρ p → Check ρ q) := Iff.rfl
omit [IsPA M] in
theorem equivAt (ρ : Fin n → M) (p q : LaverReflection.F) :
    Check ρ (iffF p q) ↔ (Check ρ p ↔ Check ρ q) := sat_iff ρ (p n) (q n)
omit [IsPA M] in
theorem negative (ρ : Fin n → M) (p : LaverReflection.F) :
    Check ρ (no p) ↔ ¬ Check ρ p := Iff.rfl
omit [IsPA M] in
theorem allAt (ρ : Fin n → M) (p : T → LaverReflection.F) :
    Check ρ (each p) ↔ ∀ x, Check (ext x ρ) (p (slot n)) := Iff.rfl
omit [IsPA M] in
theorem existAt (ρ : Fin n → M) (p : T → LaverReflection.F) :
    Check ρ (someF p) ↔ ∃ x, Check (ext x ρ) (p (slot n)) := sat_ex ρ (p (slot n) (n+1))
omit [IsPA M] in
theorem eqAt (ρ : Fin n → M) (x y : T) :
    Check ρ (eqn x y) ↔ V ρ x = V ρ y := Iff.rfl
omit [IsPA M] in
theorem ltAt (ρ : Fin n → M) (x y : T) :
    Check ρ (less x y) ↔ lt (V ρ x) (V ρ y) := Iff.rfl
theorem getAt (ρ : Fin n → M) (x y z : T) :
    Check ρ (Signs.get x y z) ↔ Gets (V ρ x) (V ρ y) (V ρ z) := sat_read ρ (x n) (y n) (z n)
theorem hitAt (ρ : Fin n → M) (x y z : T) :
    Check ρ (Signs.hit x y z) ↔ mark (V ρ x) (V ρ y) (V ρ z) := signAt ρ (x n) (y n) (z n)


structure Flat (w : Signs.World) : Prop where
  universeAt : ∀ {n : Nat} (ρ : Fin n → M) (x : T), Check ρ (w.dom x)
  unequal : ∀ {n : Nat} (ρ : Fin n → M) (x y : T), ¬Check ρ (w.same x y)
  unrelated : ∀ {n : Nat} (ρ : Fin n → M) (x y : T), ¬Check ρ (w.mem x y)

theorem fixedFlat (u i : T) : Flat (M := M) (Signs.bottom u i) where
  universeAt ρ x := domAt ρ u i x
  unequal ρ x y := sameAt ρ u i x y
  unrelated ρ x y := memAt ρ u i x y

end LTF.LA5.SignRules
