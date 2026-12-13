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
  apply T.restrict (q := b :: ka :: p) _ hb
  intro x hx
  simp only [List.mem_cons] at hx ⊢
  exact hx.imp_right Or.inr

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
  | zero => exact ⟨p, fun _ h => h, hp, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ k ih =>
    obtain ⟨q, pq, hq, hd⟩ := ih
    by_cases e : D.ready k p
    · obtain ⟨u, qu, hu, du⟩ := D.extend k q hq (D.later k p q pq e)
      refine ⟨u, fun _ h => qu (pq h), hu, ?_⟩
      intro i hi h
      by_cases eq : i = k
      · exact eq.symm ▸ du
      exact D.keep i q u qu (hd i (by omega) h)
    · refine ⟨q, pq, hq, ?_⟩
      intro i hi h
      have ne : i ≠ k := fun eq => e (eq ▸ h)
      exact hd i (by omega) h

/-- A deterministic choice of transition is sufficient. No compactness. -/
noncomputable def Tasks.stage (p : Cond) (hp : T.live p) : Nat → {q : Cond // T.live q}
  | 0 => ⟨p, hp⟩
  | k+1 =>
    let u := D.stage p hp k
    let h := D.sweep k u.property
    ⟨Classical.choose h, (Classical.choose_spec h).2.1⟩

variable (p : Cond) (hp : T.live p)
include hp

theorem Tasks.step (k : Nat) :
    D.round k (D.stage p hp k).val (D.stage p hp (k+1)).val := by
  rw [Tasks.stage _ _ _ (k+1)]
  exact Classical.choose_spec (D.sweep k (D.stage p hp k).property)

theorem Tasks.mono {i j : Nat} (le : i ≤ j) :
    (D.stage p hp i).val ⊆ (D.stage p hp j).val := by
  induction j, le using Nat.le_induction with
  | base => exact fun _ h => h
  | succ j _ ih => exact fun _ h => (D.step p hp j).1 (ih h)

theorem Tasks.fair (i n : Nat) (h : D.ready i (D.stage p hp n).val) :
    D.done i (D.stage p hp (max n (i+1) + 1)).val :=
  (D.step p hp _).2.2 i (by omega)
    (D.later i _ _ (D.mono p hp (by omega)) h)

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
