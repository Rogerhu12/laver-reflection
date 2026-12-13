import LTF.LT1.Witness
import LTF.A.AssignmentAccess

/-! Supply an internal list for T04, including in nonstandard
models. The terminal digit is the very K from the cut. All earlier
digits are read from the same list by the exact suffix graph. -/
namespace LTF.LT1
open Laver.Arith LTF.A.Model LTF.L1
open LTF.Endpoint (a)
open LTF.G.UnitPA.Coded (sat_read)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M]

/-- Induct on the slot in PA, adding a new head in the step. -/
theorem terminal (m k : M) : ∃ h, Gets h m k := by
  have d : Definable (fun j : M => ∃ h, Gets h j k) := by
    unfold Definable Gets Drops DropClosed mark bit pair S
    definable
  apply induction_on m d
  · exact ⟨pair k (num 0),gets_first _ _⟩
  · rintro j ⟨h,hh⟩
    exact ⟨pair (num 0) h,gets_next _ hh⟩

theorem readable {h m k : M} (last : Gets h m k) (j : M) (hj : le j m) :
    ∃ x, Gets h j x := by
  rcases hj with ltj|rfl
  · obtain ⟨y,_,hd⟩ := last
    exact get_of_drop hd ltj
  · exact ⟨k,last⟩

theorem zeroDigit (ρ : Fin 14 → M) (h : M) (last : Gets h (ρ 6) (ρ 5)) :
    sat (ext h ρ) (Top.first a) := by
  obtain ⟨x,hx⟩ := readable last (num 0) (zero_le _)
  rw [Top.first,sat_ex]
  refine ⟨x,?_⟩
  rw [sat_and,sat_read,sat_and,LT3.interpretAt 8]
  exact ⟨hx,LT3.typed 8 _ 0,rfl⟩

theorem adjacentDigits (ρ : Fin 14 → M) (h : M) (last : Gets h (ρ 6) (ρ 5)) :
    sat (ext h ρ) (Top.chain a) := by
  intro j hj
  have ltj : lt j (ρ 6) := hj
  obtain ⟨x,hx⟩ := readable last j (le_of_lt ltj)
  obtain ⟨y,hy⟩ := readable last (S j) (succ_le_of_lt ltj)
  rw [sat_ex]
  refine ⟨x,?_⟩
  rw [sat_ex]
  refine ⟨y,?_⟩
  let σ := ext y (ext x (ext j (ext h ρ)))
  simp only [sat_and,sat_read,LT3.interpretAt 10]
  exact ⟨hx,hy,LT3.typed 10 σ 1,LT3.typed 10 σ 0,rfl⟩

theorem nameAt (ρ : Fin 14 → M) : sat ρ (Top.name a) := by
  obtain ⟨h,last⟩ := terminal (ρ 6) (ρ 5)
  rw [Top.name,sat_ex]
  refine ⟨h,?_⟩
  rw [sat_and,sat_read,sat_and]
  exact ⟨last,zeroDigit ρ h last,adjacentDigits ρ h last⟩

theorem t04 : Proof Δ (Top.name a) :=
  I.consequence fun _ _ _ ρ _ => nameAt ρ

end LTF.LT1
