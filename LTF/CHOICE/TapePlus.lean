import LTF.CHOICE.TapeReflect
import LTF.Transfer.Interface

/-! Adding Choice leaves each existing tape valid at the original
proof number. Only the converse implication can require a new tape. -/
namespace LTF.CHOICE.Tape
open LaverReflection
open LTF.A.Model (Ops sat sat_and sat_ex ext)
open LTF.A.Model (IsPA completeness sat_iff)
open LTF.Transfer
open Laver.Arith (PA Form)
variable {M : Type} [Ops M] {n : Nat}

theorem oldRow (H : Prior) (x : T) : Expands (proofRule H x) (plusRule H x) :=
  insertRight (p := proofRule H x) (q := choiceRow H x)

theorem sameTape (d q : T) : Expands (prfTE d q) (prfPlus d q) :=
  tapeMono oldRow d (tag 5 [q])

theorem includeTE (ρ : Fin n → M) (d q : T) :
    sat ρ (prfTE d q n) → sat ρ (prfPlus d q n) :=
  sameTape d q ρ

theorem reverseReflection : PA (.imp (reflection prfPlus) RFN) := by
  apply reverseIndependent (prfPlus (slot 2) (slot 4) 5)
  intro M ops pa ρ
  exact includeTE ρ (slot 2) (slot 4)

def GraphAt (ρ : Fin 2 → M) :=
  sat ρ (arGraph (slot 0) (slot 1) 2)

def ProofAt (P : Prf) (ρ : Fin 2 → M) (d : M) :=
  sat (ext d ρ) (P (slot 2) (slot 1) 3)

def Forward : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M] (ρ : Fin 2 → M) (d : M),
    GraphAt ρ → ProofAt prfPlus ρ d → ∃ e, ProofAt prfTE ρ e

theorem provAt (P : Prf) (ρ : Fin 2 → M) :
    sat ρ (prov P (slot 1) 2) ↔ ∃ d, ProofAt P ρ d :=
  sat_ex ρ (P (slot 2) (slot 1) 3)

theorem provTE (ρ : Fin 2 → M) :
    sat ρ (prov prfTE (slot 1) 2) → sat ρ (prov prfPlus (slot 1) 2) :=
  existsMono (f := fun d => prfTE d (slot 1)) (g := fun d => prfPlus d (slot 1))
    (fun d => sameTape d (slot 1)) ρ

theorem provPlus [IsPA M] (h : Forward) (ρ : Fin 2 → M) (g : GraphAt ρ) :
    sat ρ (prov prfPlus (slot 1) 2) → sat ρ (prov prfTE (slot 1) 2) := by
  intro valid
  obtain ⟨d,p⟩ := (provAt prfPlus ρ).mp valid
  exact (provAt prfTE ρ).mpr (h M ρ d g p)

private theorem ofModels (P Q : Prf)
    (h : ∀ (M : Type) [Ops M] [IsPA M] (ρ : Fin 2 → M), GraphAt ρ →
      (sat ρ (prov P (slot 1) 2) ↔ sat ρ (prov Q (slot 1) 2))) :
    PA (EquivAr P Q) := by
  apply completeness
  intro M ops pa
  change ∀ a q : M, GraphAt (ext q (ext a Fin.elim0)) →
    sat (ext q (ext a Fin.elim0)) (.iff (prov P (slot 1) 2) (prov Q (slot 1) 2))
  intro a q g
  exact (sat_iff _ _ _).mpr (h M _ g)

theorem equivAr (h : Forward) : PA (EquivAr prfPlus prfTE) := by
  apply ofModels
  intro M ops pa ρ g
  exact ⟨provPlus h ρ g,provTE ρ⟩

theorem equivArRev (h : Forward) : PA (EquivAr prfTE prfPlus) := by
  apply ofModels
  intro M ops pa ρ g
  exact ⟨provTE ρ,provPlus h ρ g⟩

#print axioms sameTape
#print axioms reverseReflection
#print axioms equivAr
end LTF.CHOICE.Tape
