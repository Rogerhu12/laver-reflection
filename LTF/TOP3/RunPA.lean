import LTF.TOP3.CriticalTest
import LTF.TOP3.Reading
import LTF.H6.Rank

/-!
# Return the critical witnesses at the exact six names

The table proof is independent of this binding operation.  Both it and
the graph proof use the unchanged context of fourteen slots.
-/
namespace LTF.TOP3
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env atUn pop)
open LTF.D.Internal.Supply (hide)

namespace Reading
variable {M : Type} [Ops M] {α : Type} {r : α → α → Prop}
  {a : I.Levels} {ρ : Fin 8 → M} {j : Nat} (R : Reading a ρ r)

def snoc (j : Nat) (θ : Nat → α) (x : α) (i : Nat) := if i < j then θ i else x

theorem extend {σ : Fin (8+j) → M} {θ : Nat → α} {d : M} {x : α}
    (h : ∀ i, R.link (σ (index j i)) (θ i)) (e : R.link d x) :
    ∀ i, R.link (ext d σ (index (j+1) i)) (snoc j θ x i) := by
  intro i
  by_cases lt : i < j
  · have eq : index (j+1) i = (index j i).succ := by
      apply Fin.ext
      change j+1-1-i = j-1-i+1
      omega
    rw [eq,snoc,if_pos lt]
    exact h i
  · have eq : index (j+1) i = 0 := by
      apply Fin.ext
      change j+1-1-i = 0
      omega
    rw [eq,snoc,if_neg lt]
    exact e

theorem runAt (σ : Fin 14 → M) (θ : Nat → α) (base : env 6 σ = ρ)
    (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (run : Critical.Sem r (θ 0) (θ 1) (θ 5)) :
    sat σ (hide 14 4 (Top.run a)) := by
  obtain ⟨D,f,z,b,w⟩ := run
  obtain ⟨d,hd⟩ := R.onto D
  obtain ⟨g,hg⟩ := R.onto f
  obtain ⟨o,ho⟩ := R.onto z
  obtain ⟨u,hu⟩ := R.onto b
  let τ := ext u (ext o (ext g (ext d σ)))
  let η := snoc 9 (snoc 8 (snoc 7 (snoc 6 θ D) f) z) b
  have h : ∀ i, R.link (τ (index 10 i)) (η i) :=
    R.extend (R.extend (R.extend (R.extend names hd) hg) ho) hu
  have old : env 10 τ = ρ := base
  have read (p : B.ArithGraph.Scoped 10) :
      sat τ (Top.part a 10 p) ↔ B.Fm.Holds r η p.body :=
    R.part p τ η old h
  simp only [hide,sat_ex]
  refine ⟨d,g,o,u,?_⟩
  change sat τ (Top.run a)
  simp only [Top.run,sat_and]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [Top.typedRun,sat_and,atUn 10,old]
    exact ⟨(R.typed d).mpr ⟨D,hd⟩,(R.typed g).mpr ⟨f,hg⟩,
      (R.typed o).mpr ⟨z,ho⟩,(R.typed u).mpr ⟨b,hu⟩⟩
  · apply (read (B.ArithGraph.successor 0 6)).mpr
    apply (B.ArithGraph.holds_successor ..).mpr
    exact w.succ
  · apply (read (B.EmbeddingFormula.mapsTo 7 6 1)).mpr
    apply (H6.FiniteGraph.holds_maps ..).mpr
    exact w.graph
  · apply (read (B.ArithGraph.numeral 0 8)).mpr
    apply (B.ArithGraph.holds_numeral ..).mpr
    exact w.zero
  · apply (read (B.ArithGraph.entry 7 8 9)).mpr
    apply (B.ArithGraph.holds_entry ..).mpr
    exact w.start
  · apply (read (B.EmbeddingFormula.firstMoved 5 1 9)).mpr
    apply (Critical.holds_first ..).mpr
    exact w.first
  · rw [Top.iteration,sat]
    intro c
    rw [sat,atUn 11,pop 10,old,sat]
    intro dc hc
    obtain ⟨x,hx⟩ := (R.typed c).mp dc
    have all := R.extend h hx
    have below : r x (θ 0) :=
      (R.member (j := 11) (ext c τ) 0 10 old hx (all 0)).mp hc
    apply (R.part (B.EmbeddingFormula.iterateAt 7 5 10 (m := 11))
      (ext c τ) (snoc 10 η x) old all).mpr
    apply (Critical.holds_step ..).mpr
    exact (w.steps x below)

end Reading

namespace Critical
variable {α : Type} {r : α → α → Prop} {K l e : α}

/-- The action is applied to the very graph provided by the construction.
The only slice needed in the omega route is on the indicated object. -/
structure Seed (r : α → α → Prop) (K l e : α) : Prop where
  put : Adjoin r
  action : ∃ (b : α) (band : α → α → Prop), First r l e b ∧
    (∀ z, (∀ x, ¬ r x z) → band z b) ∧ Advance r K l e band ∧
    ∀ w, r w l → (∀ x, r x w ↔ B.ArithGraph.InOmega r x) →
      G.Row r (fun i => r i w ∧ Good r K l e b band i)

theorem ofSeed (h : Seed r K l e) (natK : B.ArithGraph.InOmega r K)
    (above : ∃ w, r w l ∧ ∀ x, r x w ↔ B.ArithGraph.InOmega r x) :
    Sem r K l e := by
  obtain ⟨b,band,first,start,advance,cut⟩ := h.action
  obtain ⟨w,below,omega⟩ := above
  obtain ⟨D,g,z,run⟩ :=
    viaCut h.put natK omega first start advance (cut w below omega)
  exact ⟨D,g,z,b,run⟩

variable {a : I.Levels} {Γ : Context 14}

/-- A single interpretation and the six labels already in the local context.
The action need only be supplied for these names. -/
def Input (a : I.Levels) (Γ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Γ →
    ∃ (α : Type) (r : α → α → Prop) (R : Reading a (env 6 σ) r)
      (θ : Nat → α), (∀ i, R.link (σ (Reading.index 6 i)) (θ i)) ∧
      Seed r (θ 0) (θ 1) (θ 5)

theorem hidden (input : Input a Γ) (num : Proof Γ (Top.natK a))
    (beyond : Proof Γ (Top.beyond a)) : Proof Γ (hide 14 4 (Top.run a)) := by
  apply I.consequence
  intro M _ _ σ ctx
  obtain ⟨A,R0,R,θ,names,h⟩ := input M σ ctx
  have n := (R.part (B.ArithGraph.natural 0 (m := 6)) σ θ rfl names).mp
    (soundCtx num σ ctx)
  have b := (R.part (B.EmbeddingFormula.aboveOmega 1 (m := 6)) σ θ rfl names).mp
    (soundCtx beyond σ ctx)
  rw [B.ArithGraph.holds_natural] at n
  rw [H6.Rank.aboveAt] at b
  exact R.runAt σ θ rfl names (ofSeed h n b)

/-- Use the verified run itself as the reversed four-slot cut. -/
theorem components (p : Proof Γ (hide 14 4 (Top.run a))) :
    Top.RunProof a Γ := by
  let Ω := Top.run a :: Top.raised Γ 4
  have h : Proof Ω (Top.run a) := .here _ _
  unfold Top.run at h
  exact ⟨Top.run a,p,h.fst,h.snd.fst,h.snd.snd.fst,h.snd.snd.snd.fst,
    h.snd.snd.snd.snd.fst,h.snd.snd.snd.snd.snd.fst,h.snd.snd.snd.snd.snd.snd⟩

theorem runProof (input : Input a Γ) (num : Proof Γ (Top.natK a))
    (beyond : Proof Γ (Top.beyond a)) : Top.RunProof a Γ :=
  components (hidden input num beyond)

#print axioms hidden
#print axioms runProof
end Critical
end LTF.TOP3
