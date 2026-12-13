import Std

/-!
Finite conditions. All results in this file are metatheorems.
A realizer includes its own assignment, trial and record histories.
Lengths are lower bounds, indexed starting at one edge.
-/

namespace LTF.F

abbrev Cond := List Nat

structure Trials (R : Type) where
  good : R → Prop
  edges : R → Nat
  holds : R → Nat → Prop

namespace Trials
variable {R : Type} (T : Trials R)

def realizes (p : Cond) (k : Nat) (r : R) : Prop :=
  T.good r ∧ k + 1 ≤ T.edges r ∧ ∀ a ∈ p, T.holds r a

def live (p : Cond) : Prop := ∀ k, ∃ r, T.realizes p k r

theorem restrict {p q : Cond} (le : p ⊆ q) (h : T.live q) : T.live p := by
  intro k
  obtain ⟨r, hg, hl, ht⟩ := h k
  exact ⟨r, hg, hl, fun a ha => ht a (le ha)⟩

/-- Local interface for transporting a prefix when a command fails.
The first option is a tail carrying the command. The second uses
the moved prefix with the new names. Both retain the failure test. -/
def splitAtEdge (p extra : Cond) (cmd : Nat) : Prop :=
  ∀ m k, ∃ budget, ∀ r, T.realizes p budget r →
    (∃ u, T.realizes (cmd :: p) k u) ∨
    (∃ u, T.realizes (extra ++ p) m u)

theorem reject {p extra : Cond} {cmd : Nat} (hp : T.live p)
    (edge : T.splitAtEdge p extra cmd) (no : ¬ T.live (extra ++ p)) :
    T.live (cmd :: p) := by
  obtain ⟨m, hm⟩ := Classical.not_forall.mp no
  intro k
  obtain ⟨b, hb⟩ := edge m k
  obtain ⟨r, hr⟩ := hp b
  exact (hb r hr).resolve_right hm

theorem witness {p extra : Cond} {cmd : Nat} (hp : T.live p)
    (edge : T.splitAtEdge p extra cmd) (blocked : ¬ T.live (cmd :: p)) :
    T.live (extra ++ p) :=
  Classical.byContradiction fun no => blocked (T.reject hp edge no)

theorem decideSign {p : Cond} {a b ka kb : Nat} (hp : T.live p)
    (ea : T.splitAtEdge p [a] ka) (eb : T.splitAtEdge (ka :: p) [b] kb)
    (dual : ∃ k, ∀ r, T.good r → k + 1 ≤ T.edges r →
      T.holds r kb → T.holds r ka → False) :
    T.live (a :: p) ∨ T.live (b :: p) := by
  by_cases h : T.live (a :: p)
  · exact .inl h
  right
  have hk := T.reject hp ea h
  have hb := T.witness hk eb (by
    intro bad
    obtain ⟨k, hdual⟩ := dual
    obtain ⟨r, hg, hl, ht⟩ := bad k
    exact hdual r hg hl (ht kb (by simp)) (ht ka (by simp)))
  refine T.restrict (q := b :: ka :: p) ?_ hb
  intro x hx
  simp only [List.mem_cons] at hx ⊢
  exact hx.elim Or.inl (fun h => Or.inr (Or.inr h))

/-- Eligibility may become true later. Completed items persist. -/
structure Tasks where
  ready : Nat → Cond → Prop
  done : Nat → Cond → Prop
  later : ∀ i p q, p ⊆ q → ready i p → ready i q
  keep : ∀ i p q, p ⊆ q → done i p → done i q
  extend : ∀ i p, T.live p → ready i p → ∃ q, p ⊆ q ∧ T.live q ∧ done i q

variable {T} (D : T.Tasks)

def Tasks.round (k : Nat) (p q : Cond) : Prop :=
  p ⊆ q ∧ T.live q ∧ ∀ i, i < k → D.ready i p → D.done i q

theorem Tasks.sweep (k : Nat) {p : Cond} (hp : T.live p) : ∃ q, D.round k p q := by
  induction k with
  | zero => exact ⟨p, by intro _ h; exact h, hp, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ k ih =>
    obtain ⟨q, pq, hq, hd⟩ := ih
    by_cases e : D.ready k p
    · obtain ⟨u, qu, hu, du⟩ := D.extend k q hq (D.later k p q pq e)
      refine ⟨u, by intro _ h; exact qu (pq h), hu, ?_⟩
      intro i hi h
      by_cases eq : i = k
      · subst i; exact du
      exact D.keep i q u qu (hd i (by omega) h)
    · refine ⟨q, pq, hq, ?_⟩
      intro i hi h
      have ne : i ≠ k := fun eq => e (eq ▸ h)
      exact hd i (by omega) h

def pair (x y : Nat) := 2 ^ x * (2*y+1)

theorem unpair {x y u v : Nat} (h : pair x y = pair u v) : x = u ∧ y = v := by
  induction x generalizing u with
  | zero =>
    cases u with
    | zero => simp only [pair, Nat.pow_zero, Nat.one_mul] at h; omega
    | succ u =>
      simp only [pair, Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h
      rw [Nat.mul_comm (2^u) 2, Nat.mul_assoc] at h
      omega
  | succ x ih =>
    cases u with
    | zero =>
      simp only [pair, Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h
      rw [Nat.mul_comm (2^x) 2, Nat.mul_assoc] at h
      omega
    | succ u =>
      have s (a b : Nat) : pair (a+1) b = 2 * pair a b := by
        unfold pair
        rw [Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc]
      rw [s, s] at h
      have e := ih (u := u) (by omega)
      omega

def code : Cond → Nat
  | [] => 0
  | x :: xs => pair x (code xs)

theorem code_inj {p q : Cond} (h : code p = code q) : p = q := by
  have nz (a b : Nat) : pair a b ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (by omega))
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons b ys => exact False.elim (nz b (code ys) h.symm)
  | cons a xs ih =>
    cases q with
    | nil => exact False.elim (nz a (code xs) h)
    | cons b ys =>
      have e := unpair (x := a) (y := code xs) (u := b) (v := code ys) h
      rw [e.1, ih e.2]

def Tasks.least (k : Nat) (p q : Cond) : Prop :=
  D.round k p q ∧ ∀ u, D.round k p u → code q ≤ code u

theorem Tasks.minimum (k : Nat) {p : Cond} (hp : T.live p) : ∃ q, D.least k p q := by
  have aux (n : Nat) : ∀ q, code q = n → D.round k p q → ∃ u, D.least k p u := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro q eq hq
      by_cases small : ∃ u, D.round k p u ∧ code u < n
      · obtain ⟨u, hu, lt⟩ := small
        exact ih _ lt u rfl hu
      · refine ⟨q, hq, ?_⟩
        intro u hu
        rw [eq]
        exact Nat.le_of_not_gt (fun lt => small ⟨u, hu, lt⟩)
  obtain ⟨q,hq⟩ := D.sweep k hp
  exact aux _ q rfl hq

/-- Finite derivation of a stage. Only the last condition is exposed. -/
inductive Tasks.atStage (D : Trials.Tasks T) (p : Cond) : Nat → Cond → Prop where
  | start : Tasks.atStage D p 0 p
  | next {k : Nat} {q u : Cond} :
      Tasks.atStage D p k q → D.least k q u → Tasks.atStage D p (k+1) u

theorem Tasks.unique {p q u : Cond} {k : Nat}
    (e : D.atStage p k q) (f : D.atStage p k u) : q = u := by
  induction e generalizing u with
  | start => cases f; rfl
  | next _ h ih =>
    cases f with
    | next prev g =>
      cases ih prev
      exact code_inj (Nat.le_antisymm (h.2 _ g.1) (g.2 _ h.1))

theorem Tasks.existsStage (p : Cond) (hp : T.live p) (k : Nat) :
    ∃ q, D.atStage p k q ∧ T.live q := by
  induction k with
  | zero => exact ⟨p, .start, hp⟩
  | succ k ih =>
    obtain ⟨q, e, hq⟩ := ih
    obtain ⟨u, hu⟩ := D.minimum k hq
    exact ⟨u, .next e hu, hu.1.2.1⟩

/-- A convenient projection of the unique finite answer. -/
noncomputable def Tasks.stage (p : Cond) (hp : T.live p) (k : Nat) : {q : Cond // T.live q} :=
  ⟨Classical.choose (D.existsStage p hp k), (Classical.choose_spec (D.existsStage p hp k)).2⟩

variable (p : Cond) (hp : T.live p)
include hp

theorem Tasks.graph (k : Nat) : D.atStage p k (D.stage p hp k).val :=
  (Classical.choose_spec (D.existsStage p hp k)).1

theorem Tasks.step (k : Nat) :
    D.round k (D.stage p hp k).val (D.stage p hp (k+1)).val := by
  obtain ⟨u, hu⟩ := D.minimum k (D.stage p hp k).property
  have eq := D.unique (D.graph p hp (k+1)) (.next (D.graph p hp k) hu)
  rw [eq]
  exact hu.1

theorem Tasks.mono {i j : Nat} (le : i ≤ j) :
    (D.stage p hp i).val ⊆ (D.stage p hp j).val := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    subst i
    intro _ h; exact h
  | succ j ih =>
    by_cases e : i = j+1
    · subst i; intro _ h; exact h
    exact by intro _ h; exact (D.step p hp j).1 (ih (by omega) h)

theorem Tasks.fair (i n : Nat) (h : D.ready i (D.stage p hp n).val) :
    D.done i (D.stage p hp (max n (i+1) + 1)).val :=
  (D.step p hp (max n (i+1))).2.2 i (by omega)
    (D.later i _ _ (D.mono p hp (Nat.le_max_left n (i+1))) h)

def Tasks.picked (a : Nat) : Prop := ∃ n, a ∈ (D.stage p hp n).val

theorem Tasks.gather (xs : Cond) (h : ∀ a ∈ xs, D.picked p hp a) :
    ∃ n, xs ⊆ (D.stage p hp n).val := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨i, hi⟩ := h a (by simp)
    obtain ⟨j, hj⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨max i j, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact D.mono p hp (Nat.le_max_left i j) hi
    · exact D.mono p hp (Nat.le_max_right i j) (hj hb)

theorem Tasks.common (xs : Cond) (h : ∀ a ∈ xs, D.picked p hp a) :
    T.live xs := by
  obtain ⟨n, hn⟩ := D.gather p hp xs h
  exact T.restrict hn (D.stage p hp n).property

end Trials
end LTF.F

#check LTF.F.Trials.decideSign
#print axioms LTF.F.Trials.Tasks.fair
#print axioms LTF.F.Trials.Tasks.common
