import LTF.LA2.Reflexivity

namespace LTF.LA2
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint
open LTF.Endpoint.Signs
open LaverReflection (T slot N)
open LTF.G.UnitPA.Coded (sat_read)
open LTF.F.Joint.Decode (signAt)
open LTF.B.HeadCheck (numCons)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

def diagonalAt (p : Form 7) : Form 7 :=
  (F.Internal.skip p).inst (B.Internal.nodeT 0 [.var 0,.var 0])

def diagonal : Form 7 := diagonalAt Signs.truth

private theorem reject (p : Form 7)
    (no : ∀ (K : Type) [Ops K] [IsPA K] (σ : Fin 7 → K) (i : K),
      σ 0 = diag i → ¬ sat σ p) : Proof [] (.neg (diagonalAt p)) := by
  apply I.consequence
  intro N o a ρ _
  rw [sat,diagonalAt,sat_inst]
  let σ := fun j : Fin 6 => ρ j.succ
  have e : ρ = ext (ρ 0) σ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  intro h
  have hs : sat (ext (diag (ρ 0)) (ext (ρ 0) σ)) (F.Internal.skip p) := by
    rw [← e]
    exact h
  exact no N _ (ρ 0) rfl ((I.sat_skip σ _ _ p).mp hs)

theorem rejectsAll : Proof [] (.neg diagonal) :=
  reject Signs.truth (by intro K ops pa σ i e; exact refute σ e)

private theorem specialAt (p : Form 7) (n : Nat)
    (no : ∀ (K : Type) [Ops K] [IsPA K] (ρ : Fin 6 → K), ¬ sat (ext (num n) ρ) p) :
    Proof [] (.neg (p.inst (.num n))) := by
  apply I.consequence
  intro N o a ρ _
  rw [sat,sat_inst]
  exact no N ρ

theorem rejectsRefl : Proof [] (.neg (Signs.truth.inst (.num (B.Fm.eq 0 0).code))) :=
  specialAt Signs.truth (B.Fm.eq 0 0).code (by intro K ops pa ρ; exact refute _ codeEq)

#print axioms rejectsAll
#print axioms rejectsRefl
end LTF.LA2
