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

/- Keep b abstract during the reads. No unfolding of the fixed H5
edge is needed to align the four inner binders. -/
private theorem writeName (b : I.Levels) (ρ : Fin 14 → M)
    (typeAt : ∀ (j : Nat) (τ : Fin (8+j) → M) (i : Fin (8+j)),
      sat τ (Rows.un j b.upper i))
    (emptyAt : ∀ τ : Fin 16 → M, sat τ (Top.interpret b 8 (fun _ => 0) (B.emptyAt 0)))
    (succAt : ∀ τ : Fin 18 → M,
      sat τ (Top.interpret b 10 (fun i => if i = 0 then 1 else 0) (B.succAt 0 1))) :
    sat ρ (Top.name b) := by
  obtain ⟨h,last⟩ := terminal (ρ 6) (ρ 5)
  rw [Top.name,sat_ex]
  refine ⟨h,?_⟩
  rw [sat_and,sat_read,sat_and]
  refine ⟨last,?_,?_⟩
  · obtain ⟨x,hx⟩ := readable last (num 0) (zero_le _)
    rw [Top.first,sat_ex]
    refine ⟨x,?_⟩
    rw [sat_and,sat_read,sat_and]
    let τ := ext x (ext h ρ)
    exact ⟨hx,typeAt 8 τ 0,emptyAt τ⟩
  · intro j hj
    have ltj : lt j (ρ 6) := hj
    obtain ⟨x,hx⟩ := readable last j (le_of_lt ltj)
    obtain ⟨y,hy⟩ := readable last (S j) (succ_le_of_lt ltj)
    rw [sat_ex]
    refine ⟨x,?_⟩
    rw [sat_ex]
    refine ⟨y,?_⟩
    let τ := ext y (ext x (ext j (ext h ρ)))
    simp only [sat_and,sat_read]
    exact ⟨hx,hy,typeAt 10 τ 1,typeAt 10 τ 0,succAt τ⟩

theorem nameAt (ρ : Fin 14 → M) : sat ρ (Top.name a) :=
  writeName a ρ LT3.typed
    (fun τ => (LT3.interpretAt 8 τ (fun _ => 0) (B.emptyAt 0)).mpr rfl)
    (fun τ => (LT3.interpretAt 10 τ (fun i => if i = 0 then 1 else 0)
      (B.succAt 0 1)).mpr rfl)

theorem t04 : Proof Δ (Top.name a) :=
  I.consequence fun _ _ _ ρ _ => nameAt ρ

#print axioms terminal
#print axioms t04
end LTF.LT1
