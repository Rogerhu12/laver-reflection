import LTF.G.UnitRaw

/-! The trial is recoverable from the row code itself. In particular two
interpretations of one history cannot bind different realizations r. -/
namespace LTF.G.UnitPA.Coded
open Laver.Arith
open Laver.Arith.Term (var)
open LTF.A.Model
open LTF.D.Internal.Supply (hide)

variable {M : Type} [Ops M] {n : Nat}

/-- The payload retains r even when all orbit and column witnesses
are forgotten. The arguments are Z,m,t,z,r,i,d,a,b. -/
def linked : Form 9 :=
  hide 9 4 (.eq (var 4) (code (var 0) (var 8) (var 1) (var 2) (var 3)))

theorem linked_spec (ρ : Fin 8 → M) (Z : M) :
    sat (ext Z ρ) linked ↔
      ∃ P PO O c, Z = pair c (pair (num 0) (pair (ρ 3) (pair O (pair PO P)))) := by
  simp only [linked, hide, sat_ex]
  <;> rfl

private theorem tests_cons (ρ : Fin n → M) (a : Form n) (as : List (Form n)) :
    sat ρ (tests (a :: as)) ↔ sat ρ a ∧ sat ρ (tests as) :=
  sat_and ρ a (tests as)

theorem source (ρ : Fin 8 → M) (Z : M) (h : sat (ext Z ρ) history) :
    sat (ext Z ρ) linked := by
  simp only [history, hide, sat_ex, tests_cons] at h
  obtain ⟨s,H,N,B,P,X,O,PO,c,e,_,_,_,_,_,_,_,eq,_⟩ := h
  exact (linked_spec ρ Z).mpr ⟨P,PO,O,e,eq⟩

variable (fullAt : Form 10) (other : Form 13)

theorem source_in_PA (Γ : Context 8) :
    Proof Γ (.all (.imp (q fullAt other).record linked)) := by
  apply I.consequence
  intro M _ _ ρ _ Z hz
  have h := ((data fullAt other).record_spec ρ Z).mp hz
  exact source ρ Z (((sat_and _ truthTag history).mp h.1).2)

theorem trial_unique [IsPA M] (ρ σ : Fin 8 → M) (Z : M)
    (h : sat (ext Z ρ) history) (k : sat (ext Z σ) history) :
    ρ 3 = σ 3 := by
  obtain ⟨P,PO,O,c,a⟩ := (linked_spec ..).mp (source ρ Z h)
  obtain ⟨R,RO,U,d,b⟩ := (linked_spec ..).mp (source σ Z k)
  exact (pair_inj (pair_inj (pair_inj (a.symm.trans b)).2).2).1

#check source_in_PA
#print axioms source_in_PA
#print axioms trial_unique
end LTF.G.UnitPA.Coded
