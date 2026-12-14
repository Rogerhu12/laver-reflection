import LTF.L1.Top

/-!
# Reading the fixed templates in an upper quotient

The relation between codes and objects need not assign unique names.
The equalities and memberships below are the actual tests of L1.Top,
including the existential change of representative for membership.
-/
namespace LTF.TOP3
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env atRel atUn pop)

variable {M : Type} [Ops M] {α : Type} {j : Nat}

structure Reading (a : I.Levels) (ρ : Fin 8 → M) (r : α → α → Prop) where
  link : M → α → Prop
  typed : ∀ d, sat (ext d ρ) a.upper ↔ ∃ x, link d x
  onto : ∀ x, ∃ d, link d x
  same : ∀ {d b x y}, link d x → link b y →
    (sat (ext d (ext b ρ)) a.sim ↔ x = y)
  mem : ∀ {d b x y}, link d x → link b y →
    ((∃ w, sat (ext w (ext b ρ)) a.edge ∧ link w x) ↔ r x y)

namespace Reading
variable {a : I.Levels} {ρ : Fin 8 → M} {r : α → α → Prop}
  (R : Reading a ρ r)

theorem member (σ : Fin (8+j) → M) (i k : Fin (8+j)) (base : env j σ = ρ)
    {x y : α} (h : R.link (σ i) x) (g : R.link (σ k) y) :
    sat σ (Top.member a j i k) ↔ r x y := by
  simp only [Top.member,sat_ex,sat_and,atRel (j+1),atUn (j+1),pop j,base]
  refine Iff.trans ?_ (R.mem h g)
  constructor
  · rintro ⟨w,edge,ok,sim⟩
    obtain ⟨u,hu⟩ := (R.typed w).mp ok
    have eq := (R.same hu h).mp sim
    exact ⟨w,edge,eq ▸ hu⟩
  · rintro ⟨w,edge,hw⟩
    exact ⟨w,edge,(R.typed w).mpr ⟨x,hw⟩,(R.same hw h).mpr rfl⟩

theorem interpret (p : B.Fm) (σ : Fin (8+j) → M)
    (f : Nat → Fin (8+j)) (θ : Nat → α) (base : env j σ = ρ)
    (names : ∀ i, R.link (σ (f i)) (θ i)) :
    sat σ (Top.interpret a j f p) ↔ B.Fm.Holds r θ p := by
  induction p generalizing j θ with
  | eq x y =>
    rw [Top.interpret,atRel j,base,B.Fm.Holds]
    exact R.same (names x) (names y)
  | mem x y =>
    rw [Top.interpret,B.Fm.Holds]
    exact R.member σ (f x) (f y) base (names x) (names y)
  | neg p ih =>
    rw [Top.interpret,sat,B.Fm.Holds,ih σ f θ base names]
  | imp p q ih jh =>
    rw [Top.interpret,sat,B.Fm.Holds,ih σ f θ base names,jh σ f θ base names]
  | all i p ih =>
    let g := fun k => if k = i then (0 : Fin (8+(j+1))) else (f k).succ
    have go (d : M) (x : α) (hx : R.link d x) :
        sat (ext d σ) (Top.interpret a (j+1) g p) ↔
          B.Fm.Holds r (B.Fm.setAt θ i x) p := by
      refine ih (j := j+1) (ext d σ) g (B.Fm.setAt θ i x) base ?_
      intro k
      by_cases e : k = i
      · simpa [B.Fm.setAt,g,e] using hx
      · simpa [B.Fm.setAt,g,e] using names k
    rw [Top.interpret,sat,B.Fm.Holds]
    constructor
    · intro h x
      obtain ⟨d,hd⟩ := R.onto x
      apply (go d x hd).mp
      apply h d
      rw [atUn (j+1),pop j,base]
      exact (R.typed d).mpr ⟨x,hd⟩
    · intro h d hd
      rw [atUn (j+1),pop j,base] at hd
      obtain ⟨x,hx⟩ := (R.typed d).mp hd
      exact (go d x hx).mpr (h x)

def index (j i : Nat) : Fin (8+j) := ⟨j - 1 - i,by omega⟩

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

theorem part (p : B.ArithGraph.Scoped j) (σ : Fin (8+j) → M)
    (θ : Nat → α) (base : env j σ = ρ)
    (names : ∀ i, R.link (σ (index j i)) (θ i)) :
    sat σ (Top.part a j p) ↔ B.Fm.Holds r θ p.body :=
  R.interpret p.body σ (index j) θ base names

#print axioms interpret
#print axioms extend
#print axioms part
end Reading
end LTF.TOP3
