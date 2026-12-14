import LTF.TOP2.BranchFresh

/-!
# A PA term bounding the actual command codes

A cutoff k for decision addresses does not bound their command codes.
First bound the slots of a command, including the designated witness
of a negative universal. Then take a bound over the fixed syntax trees.
In particular the witness instance is covered even if its decision
address has not yet entered the prefix.
-/
namespace LTF.TOP2.Branch.Raw
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (setAt)
open LTF.G.UnitPA (pack)
open LTF.LA2.Checker (equal opposite arrow quant)
variable {M : Type} [Ops M] {n : Nat}

private def two (j : Nat) (x y : Term n) :=
  pack (.num (j+1)) (pack x (pack y (.num 1)))

private def one (j : Nat) (x : Term n) :=
  pack (.num (j+1)) (pack x (.num 1))

private def boundSlot (i : Nat) : Term n :=
  pack (.num 1) (.num (i+1))

private def cap : Fm → Term n → Term n
  | .eq .., d => two 0 d d
  | .mem .., d => two 1 d d
  | .neg p, d => one 2 (cap p d)
  | .imp p q, d => two 3 (cap p d) (cap q d)
  | .all i p, d => two 4 (boundSlot i) (cap p (.add d (boundSlot i)))

def slots (k : Term n) : Term n := pack (.num 2) (.add k (pack (.num 4) k))

def reserve (k : Term n) : List Fm → Term n
  | [] => slots k
  | p :: ps => .add (cap p (slots k)) (reserve k ps)

def tree : Fm → List Fm
  | .eq i j => [.eq i j]
  | .mem i j => [.mem i j]
  | .neg p => .neg p :: tree p
  | .imp p q => .imp p q :: (tree p ++ tree q)
  | .all i p => .all i p :: tree p

theorem root (p : Fm) : p ∈ tree p := by cases p <;> exact .head _

variable [IsPA M] (σ : Fin n → M)

private theorem twoAt (j : Nat) {x y : M} {a b : Term n}
    (u : lt x (val σ a)) (v : lt y (val σ b)) :
    lt (LTF.H.pack j [x,y]) (val σ (two j a b)) :=
  pair_lt_pair (num_lt.mpr (Nat.lt_succ_self j))
    (pair_lt_pair u (pair_lt_pair v zero_lt_one))

private theorem oneAt (j : Nat) {x : M} {a : Term n} (u : lt x (val σ a)) :
    lt (LTF.H.pack j [x]) (val σ (one j a)) :=
  pair_lt_pair (num_lt.mpr (Nat.lt_succ_self j)) (pair_lt_pair u zero_lt_one)

private theorem slotAt (i : Nat) : lt (binder i) (val σ (boundSlot i)) :=
  pair_lt_pair zero_lt_one (num_lt.mpr (Nat.lt_succ_self i))

private theorem capAt (p : Fm) (d : Term n) (φ : Nat → M)
    (low : ∀ i, p.free i = true → lt (φ i) (val σ d)) :
    lt (compile p φ) (val σ (cap p d)) := by
  induction p generalizing d φ with
  | eq i j =>
    exact twoAt σ 0 (low i (by simp [Fm.free])) (low j (by simp [Fm.free]))
  | mem i j =>
    exact twoAt σ 1 (low i (by simp [Fm.free])) (low j (by simp [Fm.free]))
  | neg p ih => exact oneAt σ 2 (ih d φ low)
  | imp p q ih jh =>
    exact twoAt σ 3 (ih d φ (fun i h => low i (by simp [Fm.free,h])))
      (jh d φ (fun i h => low i (by simp [Fm.free,h])))
  | all x p ih =>
    refine twoAt σ 4 (slotAt σ x) (ih (.add d (boundSlot x)) (setAt φ x (binder x)) ?_)
    intro i hi
    by_cases e : i = x
    · rw [setAt,if_pos e]
      exact lt_of_lt_of_le (slotAt σ x) (le_add_left _ _)
    · rw [setAt,if_neg e]
      exact lt_of_lt_of_le (low i (by simp [Fm.free,e,hi])) (le_add_right _ _)

theorem slotName (k : Term n) {x : M} (h : lt x (val σ k)) :
    lt (name x) (val σ (slots k)) :=
  pair_lt_pair (num_lt.mpr (by decide : 1 < 2)) (lt_of_lt_of_le h (le_add_right _ _))

theorem slotCounter (k : Term n) {a : M} (h : lt a (val σ k)) :
    lt (name (counter a)) (val σ (slots k)) :=
  pair_lt_pair (num_lt.mpr (by decide : 1 < 2))
    (lt_of_lt_of_le (pair_lt_pair (num_lt.mpr (by decide : 3 < 4)) h) (le_add_left _ _))

theorem belowReserve (k : Term n) (ps : List Fm) :
    le (val σ (slots k)) (val σ (reserve k ps)) := by
  induction ps with
  | nil => exact le_refl _
  | cons p ps ih => exact le_trans ih (le_add_left _ _)

theorem covers (k : Term n) {ps : List Fm} {p : Fm} (hp : p ∈ ps) (φ : Nat → M)
    (low : ∀ i, p.free i = true → lt (φ i) (val σ (slots k))) :
    lt (compile p φ) (val σ (reserve k ps)) := by
  induction ps with
  | nil => exact (List.not_mem_nil hp).elim
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl|tail
    · exact lt_of_lt_of_le (capAt σ _ _ _ low) (le_add_right _ _)
    · exact lt_of_lt_of_le (ih tail) (le_add_left _ _)

theorem commandAt (k : Term n) {ps : List Fm} {p : Fm} (hp : p ∈ ps) {θ : Nat → M}
    (h : lt (address p θ) (val σ k)) : lt (run p θ) (val σ (reserve k ps)) :=
  covers σ k hp (name ∘ θ) (fun i hi => slotName σ k (lt_trans (below p θ i hi) h))

theorem witness (k : Term n) {ps : List Fm} {p : Fm} (hp : p ∈ ps) {θ : Nat → M} {x : Nat}
    (h : lt (address (.all x p) θ) (val σ k)) :
    lt (run p (setAt θ x (counter (address (.all x p) θ)))) (val σ (reserve k ps)) := by
  rw [atUpdate]
  apply covers σ k hp
  intro i hi
  by_cases e : i = x
  · rw [setAt,if_pos e]
    exact slotCounter σ k h
  rw [setAt,if_neg e]
  exact slotName σ k (lt_trans (below (.all x p) θ i (by simp [Fm.free,e,hi])) h)

#print axioms covers
#print axioms commandAt
#print axioms witness
end LTF.TOP2.Branch.Raw
