import LTF.L1.Clock
import LTF.LW.Outside

/-! W02 pays for both the internal orbit and the separate answer
column of the constant test. No visit for a restriction record is
transported to a different time. -/
namespace LTF.LT1
open Laver.Arith LTF.A.Model LTF.L1
open LTF.Endpoint (source)
open LTF.G.UnitPA.Coded (start)

variable {M : Type} [Ops M] [IsPA M]

private def distance : M := mul (num 8) (add (mul (num 2) (num 8)) (num 2))
private def cutoff (k : M) := add (add (add (S k) distance) (num 3)) (add (num 8) (num 2))

def answer (k : M) := add (add (S k) distance) (num 2)

theorem timeBounds (ρ : Fin 8 → M) (h : sat ρ (Clock.fit start)) :
    le (add (ρ 0) (num 2)) (S (ρ 4)) ∧
    lt (num 149) (answer (val ρ start)) ∧ le (answer (val ρ start)) (S (ρ 4)) := by
  let k := val ρ start
  have last : le (cutoff k) (S (ρ 4)) := le_of_not_lt h
  have fit : le (answer k) (S (ρ 4)) :=
    le_trans (add_le_add_left (le_of_lt (num_lt.mpr (by decide : 2 < 3))) _)
      (le_trans (le_add_right _ _) last)
  have later : le (S k) (answer k) :=
    le_trans (le_add_right _ distance) (le_add_right _ _)
  have minK : le (num 162) k := le_add_left (add (ρ 0) (num 2)) _
  have early : lt (num 149) k :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 149 < 162)) minK
  have j : le (add (ρ 0) (num 2)) k := le_add_right _ (num 162)
  exact ⟨le_trans j (le_trans (le_of_lt (lt_succ_self k)) (le_trans later fit)),
    lt_of_lt_of_le (lt_trans early (lt_succ_self _)) later,fit⟩

omit [IsPA M] in
theorem timeAt (ρ : Fin 8 → M) (y z : M) :
    LW.atRead ρ y z 0 = answer (val ρ start) := rfl

#print axioms timeBounds
#print axioms timeAt
end LTF.LT1
