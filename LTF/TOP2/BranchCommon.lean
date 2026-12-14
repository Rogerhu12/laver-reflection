import LTF.TOP2.BranchRecover

/-!
# The original table cut on names selected from one history

Keep K in slot zero. Choose the two indices, V, W and the graph e
before the width. Both the original function formula and the table
formula now use the V identified by the lower entry of the same
upper history. The fifth existential is never chosen again.

The program still needs the positive common-history sentence,
extensionality and a forward action. No sign for the old eight
conditions is required beyond the scheduled signed clauses.
-/
namespace LTF.TOP2.Branch.Common
open Laver.Arith LTF.A.Model
open LTF.B (Fm ZAx)
open LTF.B.ArithGraph (InOmega mem)
open LTF.B.EmbeddingFormula (aboveOmega mapsTo)
open LTF.L1
open LTF.L1.Rows (env atUn)
open LTF.D.Internal.Supply (hide)
open Bill (entries queries flatten products Evidence)
open Compile (eval)
open Picks (Has)
open Equalities (World obj)

def Root (w : Form 9) (φ : Nat → Term 8) (Γ : Context 8) :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 8 → N), SatCtx ρ Γ →
    Traced (signal w ρ) (Has Equalities (eval φ ρ) goal)

def chosen (φ : Nat → Term 8) (Γ : Context 8) :=
  Witnesses.select (terms φ) :: Top.raised Γ 6

def display (w : Form 9) (φ : Nat → Term 8) := levels w (terms φ 4)

def tests (ps : List Fm) := Witnesses.conditions.body :: ps

def Supply (w : Form 9) (Γ : Context 8) (zs : List ZAx) (ps : List Fm) :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 8 → N), SatCtx ρ Γ →
    ∃ t : Traced (signal w ρ) Equalities,
      Traced (signal w ρ) (Evidence zs (tests ps)) ∧
      Update.SetExt (Equalities.mem t) ∧
      ∀ x, ∃ a, Equalities.mem t x a ∧ G.Closed (Equalities.mem t) a

variable {w : Form 9} {φ : Nat → Term 8} {Γ : Context 8}

theorem choose (φ : Nat → Term 8) : Proof Γ (hide 8 6 (Witnesses.select (terms φ))) :=
  Witnesses.available (terms φ)

theorem boundary (w : Form 9) (φ : Nat → Term 8) :
    Proof (chosen φ Γ) (Rows.un 6 (display w φ).raw 1) := by
  apply I.consequence
  intro N _ _ σ ctx
  have e : val (env 6 σ) (terms φ 4) = σ 1 :=
    Witnesses.selected (terms φ) σ (ctx _ (.head _)) 4 (by decide)
  apply (LTF.L1.Rows.atUn 6 σ (display w φ).raw 1).mpr
  rw [← e]
  exact raw w (terms φ 4) (env 6 σ)

variable (ss rs ps : List Fm) (zs : List ZAx)
  (contains : ∀ z ∈ entries (queries (flatten :: ss)) (products rs), z ∈ zs)
  (root : Root w φ Γ) (supply : Supply w Γ zs ps)
include contains root supply

theorem input : Input w (chosen φ Γ) := by
  intro N _ _ σ ctx
  let ρ := env 6 σ
  have rest : SatCtx σ (Top.raised Γ 6) := fun _ h => ctx _ (.tail _ h)
  have base : SatCtx ρ Γ := Interface.Typed.raisedSat 6 σ rest
  obtain ⟨t,cert,extn,cover⟩ := supply N ρ base
  obtain ⟨rows,cuts,_⟩ := Bill.operations ss rs (tests ps) zs contains cert t extn cover
  have old : Traced (signal w ρ) (fun k u =>
      Equalities k u ∧ Signed k u Witnesses.conditions.body) :=
    cert.map (fun _ _ a => ⟨a.1,a.2.2.1 _ (.head _)⟩)
  have a := Picks.unpack [1,2,3,4,5] clauses.body ρ φ (root N ρ base)
  have selected := Witnesses.selected (terms φ) σ (ctx _ (.head _))
  exact readAt t rows cuts old (Picks.rebase (θ := eval (terms φ) ρ) (η := names σ) clauses a selected)

/-- The two ranks, beyond, order, the boundary edge and mapsTo
are consequences at the selected names themselves. -/
theorem fields :
    Interface.Premises (display w φ) (chosen φ Γ) ∧
    Proof (chosen φ Γ) (Top.beyond (display w φ)) ∧
    Proof (chosen φ Γ) (Top.ordered (display w φ)) ∧
    Proof (chosen φ Γ) (Top.member (display w φ) 6 2 1) ∧
    Proof (chosen φ Γ) (Top.functionGraph (display w φ)) := by
  have start := input ss rs ps zs contains root supply
  refine ⟨start.premises (terms φ 4),?_,?_,?_,?_⟩
  · apply I.consequence
    intro N _ _ σ ctx
    exact Ranks.part w (terms φ 4) σ (start N σ ctx) (aboveOmega 1) (fun _ _ a => a.beyond)
  · apply I.consequence
    intro N _ _ σ ctx
    exact Ranks.part w (terms φ 4) σ (start N σ ctx) (mem 1 2) (fun _ _ a => a.order)
  · apply I.consequence
    intro N _ _ σ ctx
    exact Ranks.part w (terms φ 4) σ (start N σ ctx) (mem 3 4) (fun _ _ a => a.inside)
  apply I.consequence
  intro N _ _ σ ctx
  exact Ranks.part w (terms φ 4) σ (start N σ ctx) (mapsTo 5 3 4) (fun _ _ a => a.maps)

theorem components
    (motion : ∀ (N : Type) [Ops N] [IsPA N] (σ : Fin 14 → N),
      SatCtx σ (chosen φ Γ) → ∀ t : Traced (signal w (env 6 σ)) Equalities,
        Traced (signal w (env 6 σ)) (Ranks (names σ)) →
          ∃ h, RangeCut.Motion (Equalities.mem t)
            (obj t (names σ 3)) (obj t (names σ 4)) h) :
    Interface.Components (display w φ) (chosen φ Γ) := by
  apply Interface.componentsFromChoice
  apply I.consequence
  intro N _ _ τ ctx
  let σ : Fin 14 → N := fun i => τ i.succ
  have e : τ = ext (τ 0) σ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have rest : SatCtx τ (raiseCtx (chosen φ Γ)) := fun _ p => ctx _ (.tail _ p)
  rw [e] at rest
  have prior := (raise_iff _).mp rest
  have old : SatCtx σ (Top.raised Γ 6) := fun _ p => prior _ (.tail _ p)
  obtain ⟨t,cert,extn,cover⟩ := supply N (env 6 σ) (Interface.Typed.raisedSat 6 σ old)
  have ranks := input ss rs ps zs contains root supply N σ prior
  obtain ⟨h,move⟩ := motion N σ prior t ranks
  let R := reading w (terms φ 4) (env 6 σ) (Equalities.atoms t)
  let η := obj t ∘ names σ
  have build (n : World t) (hn : InOmega (Equalities.mem t) n) :
      ∃ F S T, Interface.Triple (Equalities.mem t) n (η 3) (η 4) F S T := by
    obtain ⟨F,S,T,triple,_⟩ :=
      Bill.tripleAt ss rs (tests ps) zs contains cert t extn cover ranks move hn
    exact ⟨F,S,T,triple⟩
  have width : sat τ (Top.width (display w φ)) := ctx _ (.head _)
  rw [e] at width ⊢
  exact Interface.atWidthFrom R σ η rfl (fun _ => rfl) build (τ 0) width

#print axioms choose
#print axioms boundary
#print axioms input
#print axioms fields
#print axioms components
end LTF.TOP2.Branch.Common
