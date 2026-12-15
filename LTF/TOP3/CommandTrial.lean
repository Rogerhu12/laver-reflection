import LTF.TOP3.OrbitTrial
import LTF.TOP3.Padded

/-! The original host, count, and fixed bottom block are recovered
from the same valuation that chooses the embedded instance. -/
namespace LTF.TOP3.Command
open Laver.Arith LTF.A.Model
open LTF.H6 LTF.I.References
open LTF.E.Coded.PAQuery (Digit ColumnM sat_read sat_column)
open LTF.D.Internal.Supply (slots)
variable {M : Type} [Ops M] [IsPA M]

theorem baseHigh (η : Fin 33 → M) (ok : sat η slots.checked) : lt (num 1) (S (η 21)) := by
  have facts := ((sat_and ..).mp ((sat_and ..).mp ok).1).2
  simp only [LTF.D.Internal.Supply.Fields.facts,sat_and] at facts
  have high : lt (η 32) (η 27) := facts.1.2.1
  have pos := lt_of_le_of_lt (zero_le _) high
  have a : ColumnM (η 27) (η 26) (η 28) := (sat_column ..).mp facts.2.2.2.1
  have b : Digit (η 26) (η 28) (η 27) (η 21) := (sat_read ..).mp facts.2.2.1.2.1
  have f := makeFront a (saved pos a) (zero_le _)
  have inc := f.inc pos (le_refl _)
  rw [read_eq b] at inc
  rw [numeral 0]
  exact succ_lt_succ (lt_of_le_of_lt (zero_le _) inc)

theorem hostLength (σ : Fin 8 → M) (sel : SatCtx σ Pieces.selected) :
    le (σ 5) (σ 4) := by
  have cnt : σ 4 = add (add (σ 5) (num 323)) (add (σ 7) (σ 6)) :=
    soundCtx Pieces.count σ sel
  rw [cnt]
  exact le_trans (le_add_right _ _) (le_add_right _ _)

theorem selectedHost (σ : Fin 8 → M) (sel : SatCtx σ Pieces.selected) :
    High.Host (High.args (σ 7) (σ 6) (σ 5)) := by
  let ρ : Fin 6 → M := fun i => σ i.succ.succ
  have split : σ = ext (σ 0) (ext (σ 1) ρ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [split] at sel
  have ctx := ((High.selected_iff ρ _ _).mp sel).1
  have loc : SatCtx ρ (Time.localCtx r.plan) :=
    (raise_iff (σ 1)).mp (fun _ h => ctx _ (.tail _ (.tail _ h)))
  have env : ρ = ext (ρ 0) (ext (ρ 1) (ext (ρ 2) (High.args (ρ 5) (ρ 4) (ρ 3)))) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  refine (High.host_iff _).mpr ⟨ρ 2,ρ 1,ρ 0,?_⟩
  rw [env] at loc
  exact loc

theorem selectedSource (σ : Fin 8 → M) (sel : SatCtx σ Pieces.selected) :
    ∃ q, High.Source (σ 7) (σ 6) q ∧ Checked (σ 5) q :=
  (High.accepted_iff ..).mp (selectedHost _ sel).1

#print axioms baseHigh
#print axioms selectedHost
#print axioms selectedSource
end LTF.TOP3.Command
