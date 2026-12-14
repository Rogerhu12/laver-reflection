import LTF.TOP2.BranchReading

/-!
# Reading the two literal rank histories from finite signed clauses

The positive root for an existential assertion is checked at one
address. Its witnesses are the names dictated by the negative
universal clauses. In particular neither history, nor a proposed
test for a subset in either history, is supplied as an object here.
-/
namespace LTF.TOP2.Branch
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (Holds)
open LTF.B.EmbeddingFormula (rankStage aboveOmega limit mapsTo)
open LTF.L1
open LTF.L1.Rows (env atUn)
open LTF.TOP3.Reading (index)
variable {M α : Type} [Ops M] {π : M → α} {r : α → α → Prop}

def Positive (θ : Nat → M) (p : Fm) (k : M) (u : M → Prop) :=
  Signed k u p ∧ (lt (address p θ) k → u (address p θ))

structure Ranks (θ : Nat → M) (k : M) (u : M → Prop) : Prop where
  equality : Equalities k u
  left : Positive θ (limit (m := 6) 1).body k u
  right : Positive θ (limit (m := 6) 2).body k u
  beyond : Positive θ (aboveOmega (m := 6) 1).body k u
  order : Positive θ (.mem 1 2) k u
  source : Positive θ (rankStage (m := 6) 1 3).body k u
  target : Positive θ (rankStage (m := 6) 2 4).body k u
  inside : Positive θ (.mem 3 4) k u
  maps : Positive θ (mapsTo (m := 6) 5 3 4).body k u

variable [IsPA M] {v : M → Prop} {θ : Nat → M}

theorem Atoms.positive (A : Atoms v π r) {p : Fm} (s : Traced v (Positive θ p)) :
    Holds r (π ∘ θ) p := by
  obtain ⟨k,u,⟨_,f⟩,h,e⟩ := s.one (address p θ)
  exact (A.holds p (s.map (fun _ _ x => x.1)) θ).mp (e.mpr (f h))

theorem Atoms.valid (A : Atoms v π r) {z : B.ZAx}
    (s : Traced v (Positive θ z.form)) : B.Valid r z.form := by
  intro η
  refine (B.Fm.holds_congr z.form (s := π ∘ θ) (t := η) ?_).mp (A.positive s)
  intro i hi
  rw [B.ZAx.closed] at hi
  contradiction

theorem Ranks.histories (s : Traced v (Ranks θ)) (A : Atoms v π r) :
    Interface.Histories r (π ∘ θ) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (holds_limit (r := r) (θ := π ∘ θ) (m := 6) 1).mp
      (A.positive (s.map (fun _ _ d => d.left)))
  · exact (holds_limit (r := r) (θ := π ∘ θ) (m := 6) 2).mp
      (A.positive (s.map (fun _ _ d => d.right)))
  · exact (H6.Rank.stageAt (r := r) (s := π ∘ θ) (m := 6) 1 3).mp
      (A.positive (s.map (fun _ _ d => d.source)))
  · exact (H6.Rank.stageAt (r := r) (s := π ∘ θ) (m := 6) 2 4).mp
      (A.positive (s.map (fun _ _ d => d.target)))

def names (σ : Fin 14 → M) (i : Nat) := σ (index 6 i)

theorem Ranks.part (w : Form 9) (c : Term 8) (σ : Fin 14 → M)
    (s : Traced (signal w (env 6 σ)) (Ranks (names σ))) (p : B.ArithGraph.Scoped 6)
    (f : ∀ k u, Ranks (names σ) k u → Positive (names σ) p.body k u) :
    sat σ (Top.part (levels w c) 6 p) := by
  have t : Traced (signal w (env 6 σ)) Equalities := s.map (fun _ _ d => d.equality)
  have A := Equalities.atoms t
  let R := reading w c (env 6 σ) A
  exact (R.part p σ (Equalities.obj t ∘ names σ) rfl (fun _ => rfl)).mpr
    (A.positive (s.map f))

def Input (w : Form 9) (Δ : Context 14) :=
  ∀ (N : Type) [Ops N] [IsPA N] (σ : Fin 14 → N), SatCtx σ Δ →
    Traced (signal w (env 6 σ)) (Ranks (names σ))

theorem Input.premises {w : Form 9} {Δ : Context 14} (h : Input w Δ) (c : Term 8) :
    Interface.Premises (levels w c) Δ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply I.consequence
    intro N _ _ σ _
    simp only [Top.domain,sat_and,atUn 6]
    exact ⟨atUpper ..,atUpper ..,atUpper ..,atUpper ..,atUpper ..,atUpper ..⟩
  · apply I.consequence
    intro N _ _ σ ctx
    exact Ranks.part w c σ (h N σ ctx) (limit 1) (fun _ _ d => d.left)
  · apply I.consequence
    intro N _ _ σ ctx
    exact Ranks.part w c σ (h N σ ctx) (limit 2) (fun _ _ d => d.right)
  · apply I.consequence
    intro N _ _ σ ctx
    exact Ranks.part w c σ (h N σ ctx) (rankStage 1 3) (fun _ _ d => d.source)
  · apply I.consequence
    intro N _ _ σ ctx
    exact Ranks.part w c σ (h N σ ctx) (rankStage 2 4) (fun _ _ d => d.target)

#print axioms Ranks.histories
#print axioms Input.premises
end LTF.TOP2.Branch
