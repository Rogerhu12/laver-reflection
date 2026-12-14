import LTF.TOP2.BranchFinite
import LTF.TOP2.BranchDemand
import LTF.TOP2.LanguageDispatch

/-!
# Joint tests and the bounds for the original axiom commands

A single list of fixed formulas determines the schedule. The first
two entries ensure coverage of all atomic decisions. The remaining
syntax trees include each requested root and its subformulas.
The gate checks the arithmetic trial as well as the signed clauses.

For a closed positive root in range we bound both the original
numerical code and the command with renamed slots. This lets a
provider validate the original command and then change names.
-/
namespace LTF.TOP2.Branch.Bill
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open Compile (signedF atSigned)
variable {M : Type} [Ops M]

def schedule (ps : List Fm) := (Fm.eq 0 1 :: Fm.mem 0 1 :: ps).flatMap Raw.tree

def checks : List Fm → Form 10
  | [] => .and Compile.eqF Compile.asymmF
  | p :: ps => .and (signedF p) (checks ps)

theorem atChecks (σ : Fin 10 → M) (ps : List Fm) :
    sat σ (checks ps) ↔ Equalities (σ 0) (bit (σ 1)) ∧ AcyclicPair (σ 0) (bit (σ 1)) ∧
      ∀ p ∈ ps, Signed (σ 0) (bit (σ 1)) p := by
  induction ps with
  | nil =>
    rw [checks,sat_and,Compile.atEq,Compile.atAsymm]
    exact ⟨fun h => ⟨h.1,h.2,fun _ m => (List.not_mem_nil m).elim⟩,
      fun h => ⟨h.1,h.2.1⟩⟩
  | cons p ps ih =>
    rw [checks,sat_and,atSigned,ih]
    constructor
    · rintro ⟨h,g,a,s⟩
      refine ⟨g,a,fun q l => ?_⟩
      rcases List.mem_cons.mp l with rfl|l
      · exact h
      · exact s q l
    · exact fun ⟨g,a,s⟩ => ⟨s p (.head _),g,a,fun q l => s q (.tail _ l)⟩

def gate (ps : List Fm) := Demand.family (schedule ps) (checks ps).lift.lift

variable [IsPA M] {k : M} {p : Fm} {θ : Nat → M}

theorem oldLow (closed : ∀ i, p.free i = false) (h : lt (address p θ) k) :
    lt (num p.code) k := by
  cases p with
  | eq i j | mem i j =>
    have bad := closed i
    simp [Fm.free] at bad
  | neg q | imp q r | all i q =>
    exact lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) h

theorem spare (ps : List Fm) (ρ : Fin 8 → M) (k : M) :
    lt k (Demand.depth ps ρ k) := by
  refine lt_of_lt_of_le ?_ (Raw.belowReserve (ext k ρ) (.var 0) ps)
  exact lt_of_le_of_lt (le_add_right _ _) (snd_lt_pair ..)

theorem contains {ps : List Fm} (h : p ∈ ps) : p ∈ schedule ps :=
  List.mem_flatMap.mpr ⟨p,.tail _ (.tail _ h),Raw.root _⟩

theorem bothCodes {ps : List Fm} (hp : p ∈ ps) (ρ : Fin 8 → M)
    (closed : ∀ i, p.free i = false) (h : lt (address p θ) k) :
    lt (num p.code) (Demand.depth (schedule ps) ρ k) ∧
      lt (Raw.run p θ) (Demand.depth (schedule ps) ρ k) :=
  ⟨lt_trans (oldLow closed h) (spare _ _ _),
    (Raw.cmd (contains hp) θ).low (ext k ρ) (.var 0) h⟩

#print axioms atChecks
#print axioms bothCodes
end LTF.TOP2.Branch.Bill
