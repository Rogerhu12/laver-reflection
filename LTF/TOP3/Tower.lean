import LTF.TOP3.Segments
import LTF.G.Numerals

/-!
# Consumer at the six T01 witnesses

The two segment ranks and the domain and range of e are read at the
original six labels. The PA sequents for the history and mapsTo are used
there. No additional choice of an embedding or a width is made.
-/
namespace LTF.TOP3
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env)
open LTF.B.ArithGraph (Entry)
open LTF.D.Internal.Supply (hide)

namespace Reading
variable {M α : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} (R : Reading a ρ r)

structure Tower (m : M) (θ : Nat → α) where
  middle : α
  rank : α → α
  stage : α → α
  succ : α → α
  Y : M → α
  left : θ 1 = rank (Y (S m))
  right : θ 2 = rank (Y (S (S m)))
  source : θ 3 = Y (S m)
  target : θ 4 = Y (S (S m))
  put : Critical.Adjoin r
  laws : G.RankLaws r middle rank stage succ
  indexed : R.Indexed (S m) (fun i => rank (Y i))
  segment : ∀ i, le i (S (S m)) → G.Segment r middle rank stage succ (Y i)
  edge : ∀ i, le i (S m) → r (Y i) (Y (S i))
  shift : ∀ i, le i m → Entry r (θ 5) (Y i) (Y (S i))
  fixed : ∀ x, r x (Y (num 0)) → Entry r (θ 5) x x

variable [IsPA M]

theorem atTower (σ : Fin 14 → M) (θ : Nat → α) (base : env 6 σ = ρ)
    (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (T : R.Tower (σ 6) θ)
    (derive : G.Numerals.Kit r → H6.FiniteGraph.Maps r (θ 5) (θ 3) (θ 4) →
      Separator.Across r (θ 3) (θ 4) (θ 5))
    (name : sat σ (Top.name a))
    (maps : sat σ (Top.functionGraph a)) :
    sat σ (hide 14 4 (Top.run a)) := by
  obtain ⟨h,history⟩ := R.ofName σ base (names 0) name
  have graph := (R.part (B.EmbeddingFormula.mapsTo 5 3 4 (m := 6))
    σ θ base names).mp maps
  rw [H6.FiniteGraph.holds_maps] at graph
  change H6.FiniteGraph.Maps r (θ 5) (θ 3) (θ 4) at graph
  obtain ⟨z,_,empty⟩ := history.first
  have cross := derive (G.Numerals.ofExists ⟨z,empty⟩ T.put) graph
  rw [T.source,T.target] at graph cross
  have A := segmentAction history T.put T.laws T.Y T.indexed T.segment T.edge
    T.shift T.fixed cross graph
  rw [← T.left] at A
  exact R.runAt σ θ base names (R.ofAction history A)

theorem natAt (σ : Fin 14 → M) (θ : Nat → α) (base : env 6 σ = ρ)
    (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (name : sat σ (Top.name a)) : sat σ (Top.natK a) := by
  obtain ⟨h,history⟩ := R.ofName σ base (names 0) name
  apply (R.part (B.ArithGraph.natural 0 (m := 6)) σ θ base names).mpr
  apply (B.ArithGraph.holds_natural ..).mpr
  exact R.inOmega history

end Reading

namespace Critical
variable {a : I.Levels} {Γ : Context 14}

/-- The interface only concerns the rank construction and its associated
action. In particular it contains neither the critical graph nor its orbit. -/
def AtLevels (a : I.Levels) (Γ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Γ →
    ∃ (α : Type) (r : α → α → Prop) (R : Reading a (env 6 σ) r)
      (θ : Nat → α), (∀ i, R.link (σ (Reading.index 6 i)) (θ i)) ∧
      Nonempty (R.Tower (σ 6) θ)

end Critical
#print axioms Reading.atTower
end LTF.TOP3
