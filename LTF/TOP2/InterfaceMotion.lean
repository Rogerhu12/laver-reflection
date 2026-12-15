import LTF.TOP2.InterfaceStage

/-!
# Joint choice from the stage queries on the original six names

The reading and the stage rows are fixed before reading the labels.
The two actual histories and V ∈ W are established at those labels
before selecting the forward map. The same map handles every width.
The final witnesses are still bound together by the original cut.

In the offset-family notation, stageRows uses Catalog.worldRows,
Level.extensional, Catalog.stageCuts and Catalog.minimal. The last
three fields of Motion are Tests.member, Tests.truth and the image
identity from Catalog.graphAt. Its first field uses the lower rank
and the fixed-point clause of that same graph.
-/
namespace LTF.TOP2
open Laver.Arith LTF.A.Model
open LTF.B.ArithGraph (Entry InOmega)
open LTF.B.EmbeddingFormula (tarski)
open LTF.L1
open LTF.L1.Rows (env)
open LTF.TOP3 (Reading)
open LTF.TOP3.Reading (index)
open LTF.D.Internal.Supply (hide)
variable {α : Type} {r : α → α → Prop}

namespace RangeCut
variable {V W n : α} {h : α → α}

/-- The five entries of cuts, in order, are difference, restrict,
contained, subsets and onGraph. The sixth is previous. -/
structure StageRows (r : α → α → Prop) : Prop where
  rows : G.Rows r
  extn : Update.SetExt r
  cuts : Five r
  prev : Previous r
  minimal : ∀ D, (∃ i, r i D) → ∃ i, r i D ∧ ∀ j, r j i → ¬ r j D

structure Motion (r : α → α → Prop) (V W : α) (h : α → α) : Prop where
  fixed : ∃ U, RankBound r U ∧ ∀ x, r x U → h x = x
  member : ∀ x y, r x W → r y W → r x y → r (h x) (h y)
  truth : TableShift.Carries r W h (tarski (m := 4) 0 1 2 3).body
  image : h V = W

theorem StageRows.choose (rows : StageRows r) {l t : α}
    (left : G.Limit r l) (src : H6.Rank.Stage r l V)
    (right : G.Limit r t) (tgt : H6.Rank.Stage r t W)
    (inside : r V W) (move : Motion r V W h) (hn : InOmega r n) :
    ∃ F S T, Interface.Triple r n V W F S T ∧
      ∀ p s, Entry r T p s ↔ r p F ∧ Entry r (h S) p s := by
  obtain ⟨U,base,fixed⟩ := move.fixed
  exact tablesFromStage left src right tgt inside rows.rows rows.extn rows.cuts
    rows.prev rows.minimal base fixed move.member move.truth move.image hn

end RangeCut

namespace Interface
variable {a : I.Levels} {Δ : Context 14}

/-- This input is at arity 14. It has no parameter for a width,
a language, a table, or a supplied result of a table test. -/
def StageInput (a : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    ∃ (A : Type) (r : A → A → Prop) (R : Reading a (env 6 σ) r),
      RangeCut.StageRows r ∧
      ∀ θ : Nat → A, (∀ i, R.link (σ (index 6 i)) (θ i)) →
        Histories r θ → r (θ 3) (θ 4) → ∃ h, RangeCut.Motion r (θ 3) (θ 4) h

theorem hiddenStage (input : StageInput a Δ) (P : Premises a Δ)
    (inside : Proof Δ (Top.member a 6 2 1)) :
    Proof (widths a Δ) (hide 15 3 (cut a)) := by
  apply I.consequence
  intro M _ _ τ ctx
  let σ : Fin 14 → M := fun i => τ i.succ
  have e : τ = ext (τ 0) σ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have rest : SatCtx τ (raiseCtx Δ) := fun _ h => ctx _ (.tail _ h)
  rw [e] at rest
  have prior := (raise_iff _).mp rest
  obtain ⟨A,s,R,rows,action⟩ := input M σ prior
  obtain ⟨θ,names⟩ := labels σ R (soundCtx P.labels σ prior)
  have H := histories P σ prior R θ names
  have vw := (R.member (j := 6) σ 2 1 rfl (names 3) (names 4)).mp
    (soundCtx inside σ prior)
  obtain ⟨h,move⟩ := action θ names H vw
  have build (n : A) (hn : InOmega s n) :
      ∃ F S T, Triple s n (θ 3) (θ 4) F S T := by
    obtain ⟨F,S,T,triple,_⟩ :=
      rows.choose H.left H.source H.right H.target vw move hn
    exact ⟨F,S,T,triple⟩
  have width : sat τ (Top.width a) := ctx _ (.head _)
  rw [e] at width ⊢
  exact atWidthFrom R σ θ rfl names build (τ 0) width

/-- These are T13 through T17 on the same cut and the same tuple. -/
theorem componentsFromStage (input : StageInput a Δ) (P : Premises a Δ)
    (inside : Proof Δ (Top.member a 6 2 1)) : Components a Δ :=
  componentsFromChoice (hiddenStage input P inside)

end Interface

#print axioms RangeCut.StageRows.choose
#print axioms Interface.hiddenStage
#print axioms Interface.componentsFromStage
end LTF.TOP2
