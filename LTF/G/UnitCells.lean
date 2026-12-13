import LTF.G.UnitCode
import LTF.A.Pack
import LTF.A.TruthPA
import LTF.A.Interpret

/-! Interpret the two cases of the arithmetic cell bound in every
model of PA. The seventh list entry is the last column coordinate. -/
namespace LTF.G.UnitPA.Coded
open Laver.Arith
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

theorem sat_read (ρ : Fin n → M) (r i x : Term n) :
    sat ρ (I.Trial.read r i x) ↔ Gets (val ρ r) (val ρ i) (val ρ x) := by
  rw [I.Trial.read, A.Outer.tri, sat_sub, ← A.Bd.out_toFm, ← bv, bv_get]
  rfl

theorem sat_cell (ρ : Fin n → M) (y p : Term n) (c z : M)
    (e : val ρ y = pair c z) :
    sat ρ (cellBelow y p) ↔
      (c ≠ num 0 → ∃ t, Gets c (num 6) t ∧ lt t (val ρ p)) := by
  simp only [cellBelow, sat_ex, sat_and, sat, sat_read, val_lift]
  change (∃ a b, val ρ y = pair a b ∧
    (a ≠ num 0 → ∃ t, Gets a (num 6) t ∧ lt t (val ρ p))) ↔ _
  constructor
  · rintro ⟨a,b,h,q⟩
    have eq := (pair_inj (e.symm.trans h)).1
    rwa [eq]
  · exact fun q => ⟨c,z,e,q⟩

theorem number_below (ρ : Fin n → M) (y p : Term n) (z : M)
    (e : val ρ y = pair (num 0) z) : sat ρ (cellBelow y p) :=
  (sat_cell ρ y p _ z e).mpr (fun h => (h rfl).elim)

theorem positive_below (ρ : Fin n → M) (y p : Term n) (c : Fin 7 → M) (z : M)
    (e : val ρ y = pair (A.Model.pack c) z) :
    sat ρ (cellBelow y p) ↔ lt (c 6) (val ρ p) := by
  rw [sat_cell ρ y p _ z e]
  have nz : A.Model.pack c ≠ num 0 := by
    intro h
    have pos : lt (num 0) (A.Model.pack c) :=
      pair_pos (c 0) (A.Model.pack (fun i : Fin 6 => c i.succ))
    rw [h] at pos
    exact lt_irrefl _ pos
  have top : Gets (A.Model.pack c) (num 6) (c 6) := gets_pack c 6
  constructor
  · intro f
    obtain ⟨v,hv,ltv⟩ := f nz
    rwa [gets_unique top hv]
  · exact fun h _ => ⟨_,top,h⟩

#check positive_below
#print axioms positive_below
#print axioms number_below
end LTF.G.UnitPA.Coded
