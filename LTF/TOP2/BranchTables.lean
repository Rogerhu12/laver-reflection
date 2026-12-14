import LTF.TOP2.BranchProducts
import LTF.TOP2.BranchWitnesses
import LTF.TOP2.InterfaceAsymm

/-!
# A joint table choice on the signed branch

The program has one membership signal. Its signed atomic checks
exclude two-cycles, its two replacement instances give a Cartesian
square, and the six separation instances supply the local readings.
The ranks and forward action are still required on this quotient.
Neither an ambient minimum principle nor a further rank is used.
-/
namespace LTF.TOP2.Branch.Bill
open Laver.Arith LTF.A.Model
open LTF.B (Fm ZAx)
open LTF.B.ArithGraph (Entry InOmega)
open LTF.L1
open LTF.L1.Rows (env)
open LTF.D.Internal.Supply (hide)
open Equalities (World obj mem)
open Witnesses (Root display chosen terms)
variable {M : Type} [Ops M] [IsPA M] {v : M → Prop} {θ : Nat → M}
variable (ss rs ps : List Fm) (zs : List ZAx)
  (contains : ∀ z ∈ entries (queries (flatten :: ss)) (products rs), z ∈ zs)

include contains in
theorem tripleAt (cert : Traced v (Evidence zs ps)) (t : Traced v Equalities)
    (extn : Update.SetExt (mem t))
    (cover : ∀ x, ∃ a, mem t x a ∧ G.Closed (mem t) a)
    (ranks : Traced v (Ranks θ)) {h : World t → World t}
    (move : RangeCut.Motion (mem t) (obj t (θ 3)) (obj t (θ 4)) h)
    {n : World t} (hn : InOmega (mem t) n) :
    ∃ F S T, Interface.Triple (mem t) n (obj t (θ 3)) (obj t (θ 4)) F S T ∧
      ∀ p s, Entry (mem t) T p s ↔ mem t p F ∧ Entry (mem t) (h S) p s := by
  obtain ⟨rows,five,prev,asymm⟩ := operations ss rs ps zs contains cert t extn cover
  have A := Equalities.atoms t
  have H := Ranks.histories ranks A
  have inside : mem t (obj t (θ 3)) (obj t (θ 4)) :=
    A.positive (θ := θ) (p := .mem 3 4) (ranks.map (fun _ _ a => a.inside))
  exact RangeCut.tablesFromAsymm H.left H.source H.right H.target inside
    rows extn five prev asymm move hn

variable {w : Form 9} {φ : Nat → Term 8} {Γ : Context 8}

/-- The query program and its quotient are interpreted already at
the original eight slots. The move sees all six names and their
rank evidence before the width is read. -/
include contains in
theorem components (root : Root w φ Γ)
    (supply : ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 8 → N), SatCtx ρ Γ →
      ∃ t : Traced (signal w ρ) Equalities,
        Traced (signal w ρ) (Evidence zs ps) ∧ Update.SetExt (mem t) ∧
          ∀ x, ∃ a, mem t x a ∧ G.Closed (mem t) a)
    (motion : ∀ (N : Type) [Ops N] [IsPA N] (σ : Fin 14 → N),
      SatCtx σ (chosen φ Γ) → ∀ t : Traced (signal w (env 6 σ)) Equalities,
        Traced (signal w (env 6 σ)) (Ranks (names σ)) →
          ∃ h, RangeCut.Motion (mem t) (obj t (names σ 3)) (obj t (names σ 4)) h) :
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
  have ranks := Witnesses.input root N σ prior
  obtain ⟨h,move⟩ := motion N σ prior t ranks
  let R := reading w (terms φ 4) (env 6 σ) (Equalities.atoms t)
  let η := obj t ∘ names σ
  have build (n : World t) (hn : InOmega (mem t) n) :
      ∃ F S T, Interface.Triple (mem t) n (η 3) (η 4) F S T := by
    obtain ⟨F,S,T,triple,_⟩ :=
      tripleAt ss rs ps zs contains cert t extn cover ranks move hn
    exact ⟨F,S,T,triple⟩
  have width : sat τ (Top.width (display w φ)) := ctx _ (.head _)
  rw [e] at width ⊢
  exact Interface.atWidthFrom R σ η rfl (fun _ => rfl) build (τ 0) width

#print axioms tripleAt
#print axioms components
end LTF.TOP2.Branch.Bill
