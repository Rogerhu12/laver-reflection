import LTF.Endpoint.Fixed
import LTF.L1.Rows
import LTF.G.Bisim

/-! Interpret the internal row of ordered pairs over an arbitrary raw edge.
In particular the relation witnessing the parent comparison also matches
the children. This part needs no row construction hypotheses. -/
namespace LTF.LV
open Laver.Arith LTF.A.Model LTF.Endpoint

variable {M : Type} [Ops M]

def rel (s : Form 10) (ρ : Fin 8 → M) (x y : M) := sat (ext x (ext y ρ)) s

def env (k : Nat) (ρ : Fin (8+k) → M) : Fin 8 → M :=
  fun i => ρ (param k i)

omit [Ops M] in
theorem pop (k : Nat) (ρ : Fin (8+k) → M) (x : M) :
    env (k+1) (ext x ρ) = env k ρ := rfl

theorem oneAt (k : Nat) (ρ : Fin (8+k) → M) (p : Form 9) (i : Fin (8+k)) :
    sat ρ (L1.Rows.un k p i) ↔ sat (ext (ρ i) (env k ρ)) p := by
  rw [L1.Rows.un,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext j
  refine Fin.cases ?_ (fun l => ?_) j <;> rfl

theorem twoAt (k : Nat) (ρ : Fin (8+k) → M) (p : Form 10) (i j : Fin (8+k)) :
    sat ρ (L1.Rows.rel k p i j) ↔ sat (ext (ρ i) (ext (ρ j) (env k ρ))) p := by
  rw [L1.Rows.rel,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext l
  refine Fin.cases ?_ (fun t => ?_) l
  · rfl
  · refine Fin.cases ?_ (fun u => ?_) t <;> rfl

theorem rawAt (k : Nat) (σ : Fin (8+k) → M) (p : Form 10) (i j : Fin (8+k)) :
    sat σ (Raw.two k p i j) ↔ rel p (env k σ) (σ i) (σ j) :=
  twoAt k σ p i j

theorem wellAt (s : Form 10) (ρ : Fin 8 → M) (x : M) :
    sat (ext x ρ) (Raw.well s) ↔ G.W (rel s ρ) x := by
  simp only [Raw.well, sat, sat_ex, sat_and, rawAt 2, rawAt 3, rawAt 4,
    pop 0, pop 1, pop 2, pop 3] <;> rfl

theorem doubleAt (s : Form 10) (k : Nat) (σ : Fin (8+k) → M) (x y z : Fin (8+k)) :
    sat σ (Raw.double s k x y z) ↔ G.Double (rel s (env k σ)) (σ x) (σ y) (σ z) := by
  have disj (P Q : Prop) : (¬ P → Q) ↔ P ∨ Q := by
    constructor
    · intro h
      exact (Classical.em P).elim Or.inl (fun n => Or.inr (h n))
    · intro h n
      exact h.elim (fun p => (n p).elim) id
  simp only [Raw.double, sat, sat_iff, val, rawAt (k+1), pop k, disj] <;> rfl

theorem readsAt (s : Form 10) (k : Nat) (σ : Fin (8+k) → M) (z x y : Fin (8+k)) :
    sat σ (Raw.reads s k z x y) ↔ G.Reads (rel s (env k σ)) (σ z) (σ x) (σ y) := by
  simp only [Raw.reads, sat_ex, sat_and, rawAt (k+1), doubleAt s (k+3),
    pop k, pop (k+1), pop (k+2)] <;> rfl

theorem bisAt (s : Form 10) (ρ : Fin 8 → M) (x y z : M) :
    sat (ext z (ext x (ext y ρ))) (Raw.bis s) ↔ G.Bis (rel s ρ) (G.Reads (rel s ρ) z) := by
  simp only [Raw.bis, sat, sat_and, sat_ex, readsAt s 5, readsAt s 7,
    rawAt 6, rawAt 7, pop 0, pop 1, pop 2, pop 3, pop 4, pop 5, pop 6] <;> rfl

theorem simAt (s : Form 10) (ρ : Fin 8 → M) (x y : M) :
    sat (ext x (ext y ρ)) (Raw.sim s) ↔ G.Sim (rel s ρ) x y := by
  simp only [Raw.sim, sat_ex, sat_and, bisAt, readsAt s 3, pop 0, pop 1, pop 2] <;> rfl

theorem matching (s : Form 10) (ρ : Fin 8 → M) (x y : M)
    (h : rel (Raw.sim s) ρ x y) :
    G.MatchRow (rel s ρ) (rel (Raw.sim s) ρ) x y :=
  ((simAt s ρ x y).mp h).matching.mono (fun i j hij => (simAt s ρ i j).mpr hij)

/-- Keep the orientation of the child comparison even on the return step. -/
def bothWays (s : Form 10) : Form 8 :=
  .all (.all (.imp (Raw.two 2 (Raw.sim s) 1 0) (.and
    (.all (.imp (Raw.two 3 s 0 2) (.ex (.and (Raw.two 4 s 0 2) (Raw.two 4 (Raw.sim s) 1 0)))))
    (.all (.imp (Raw.two 3 s 0 1) (.ex (.and (Raw.two 4 s 0 3) (Raw.two 4 (Raw.sim s) 0 1))))))))

theorem rawMatching (s : Form 10) (Γ : Context 8) : Proof Γ (bothWays s) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [bothWays, sat, sat_ex, sat_and, rawAt 2, rawAt 3, rawAt 4,
    pop 0, pop 1, pop 2, pop 3]
  exact fun x y h => matching s ρ x y h

/-- R08 at the original qualified context. -/
theorem matchEdge : Proof (r.qualified q) (L1.Rows.matchEdge a) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [L1.Rows.matchEdge, sat, sat_ex, sat_and, twoAt 2, twoAt 3, twoAt 4,
    pop 0, pop 1, pop 2, pop 3]
  exact fun x _ y _ h => (matching edge ρ x y h).1

#print axioms rawMatching
#print axioms matchEdge
end LTF.LV
