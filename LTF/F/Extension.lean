import LTF.F.Saturation

/-! Local realizations for the cases of a task. -/
namespace LTF.F
open Bounded

variable {R : Type}

theorem boundedChoice (p : B) (t : Tm) (e : Nat → Nat) (w : Nat) :
    ∃ i, i ≤ w ∧ (w = term std e t → truth std (.bex t p) e →
      i < w ∧ truth std p (push i e)) := by
  by_cases h : w = term std e t ∧ truth std (.bex t p) e
  · obtain ⟨eq, x, hx, hp⟩ := h
    change x < term std e t at hx
    rw [← eq] at hx
    exact ⟨x,Nat.le_of_lt hx,fun _ _ => ⟨hx,hp⟩⟩
  · exact ⟨0,Nat.zero_le _,fun eq yes => (h ⟨eq,yes⟩).elim⟩

namespace Trials
variable (T : Trials R)

/-- A new name and its numerical test are read in an extension of the
same trial. Values are available on an initial segment. -/
structure NumberSlot (p : Cond) (a : Nat) where
  bound : R → Nat
  input : R → Nat → Nat
  termCode : Tm
  body : B
  allowed : R → Nat → Prop
  initial : ∀ r k, T.realizes p k r → ∀ i, i ≤ bound r → allowed r i
  assign : R → Nat → R
  keep : ∀ r k, T.realizes p k r → ∀ i, allowed r i → T.realizes p k (assign r i)
  check : ∀ r k, T.realizes p k r → ∀ i, allowed r i →
    (bound r = term std (input r) termCode → truth std (.bex termCode body) (input r) →
      i < bound r ∧ truth std body (push i (input r))) → T.holds (assign r i) a

variable {T}

theorem NumberSlot.extend {p : Cond} {a : Nat} (s : T.NumberSlot p a)
    (h : T.live p) : T.live (a :: p) := by
  intro k
  obtain ⟨r,hr⟩ := h k
  obtain ⟨i,le,good⟩ := boundedChoice s.body s.termCode (s.input r) (s.bound r)
  have ok := s.initial r k hr i le
  obtain ⟨hg,hl,ht⟩ := s.keep r k hr i ok
  refine ⟨s.assign r i, hg, hl, ?_⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl | mem
  · exact s.check r k hr i ok good
  · exact ht b mem

/-- These are obligations on individual trials. gap accounts for the
rank and history costs of a task in addition to its initial m+1 cuts. -/
structure Compression (T : Trials R) (p extra : Cond) (cmd : Nat) where
  gap : Nat → Nat
  valid : R → Nat → Prop
  cut : ∀ m k r, T.realizes p (m + 1 + k + gap m) r → valid r m →
    ∃ u, T.realizes (cmd :: p) k u
  move : ∀ m k r, T.realizes p (m + 1 + k + gap m) r → ¬ valid r m →
    ∃ u, T.realizes (extra ++ p) m u

theorem Compression.edge {p extra : Cond} {cmd : Nat}
    (h : T.Compression p extra cmd) : T.splitAtEdge p extra cmd := by
  intro m k
  refine ⟨m + 1 + k + h.gap m, ?_⟩
  intro r hr
  by_cases ok : h.valid r m
  · exact .inl (h.cut m k r hr ok)
  · exact .inr (h.move m k r hr ok)

/-- A command with a fresh-name alternative, including the induction
task. Either branch must mark the *same* obligation complete. -/
theorem branch {p extra : Cond} {cmd : Nat} (hp : T.live p)
    (e : T.Compression p extra cmd) :
    T.live (extra ++ p) ∨ T.live (cmd :: p) := by
  by_cases h : T.live (extra ++ p)
  · exact .inl h
  · exact .inr (T.reject hp e.edge h)

theorem forced {p extra : Cond} {cmd : Nat} (hp : T.live p)
    (e : T.Compression p extra cmd)
    (conflict : ∃ k, ∀ r, T.realizes p k r → T.holds r cmd → False) :
    T.live (extra ++ p) := by
  obtain ⟨k,clash⟩ := conflict
  apply T.witness hp e.edge
  intro h
  obtain ⟨r,hg,hl,ht⟩ := h k
  exact clash r ⟨hg,hl,fun a ha => ht a (List.mem_cons_of_mem _ ha)⟩ (ht cmd (by simp))

end Trials

theorem jointStable {run : Nat → R → Prop} (many : ∀ k, ∃ r, run k r) :
    Short.Joint (Stable run) := by
  intro l picked
  have collect (xs : List (R → Prop)) (h : ∀ a ∈ xs, Stable run a) :
      Stable run (fun r => ∀ a ∈ xs, a r) := by
    induction xs with
    | nil => exact always (by simp)
    | cons a xs ih =>
      refine both (h a (by simp)) (ih (fun b hb => h b (by simp [hb]))) ?_
      intro r ha hx b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · exact ha
      · exact hx b mem
  obtain ⟨k,hk⟩ := collect l picked
  obtain ⟨r,hr⟩ := many k
  exact ⟨r,hk k (Nat.le_refl k) r hr⟩

namespace Order
variable {N C J : Type} {A : Ops N} {run : Nat → R → Prop} {v : R → N → Nat}

theorem first (h : Laws A run v) (many : ∀ k, ∃ r, run k r)
    (m : N) : ¬ A.lt m A.zero := by
  obtain ⟨k,hk⟩ := joint h.zero (h.lt m A.zero)
  obtain ⟨r,hr⟩ := many k
  obtain ⟨z,l⟩ := hk k (Nat.le_refl _) r hr
  rw [← l,z]
  exact Nat.not_lt_zero _

theorem step (h : Laws A run v) (many : ∀ k, ∃ r, run k r)
    (m n : N) : A.lt m (A.succ n) ↔ A.lt m n ∨ m = n := by
  obtain ⟨k,hk⟩ := joint (joint (h.succ n) (h.lt m (A.succ n))) (joint (h.lt m n) (h.eq m n))
  obtain ⟨r,hr⟩ := many k
  obtain ⟨⟨s,t⟩,l,e⟩ := hk k (Nat.le_refl _) r hr
  rw [← t,← l,← e,s]
  omega

theorem linear (h : Laws A run v) (many : ∀ k, ∃ r, run k r)
    (m n : N) : A.lt m n ∨ m = n ∨ A.lt n m := by
  obtain ⟨k,hk⟩ := joint (h.lt m n) (joint (h.eq m n) (h.lt n m))
  obtain ⟨r,hr⟩ := many k
  obtain ⟨l,e,t⟩ := hk k (Nat.le_refl _) r hr
  rw [← l,← e,← t]
  omega

/-- Use one parameterized induction task for the strict initial segment.
In the level construction P is the well-foundedness test for a bottom name. -/
theorem strong (h : Laws A run v) (many : ∀ k, ∃ r, run k r)
    {E : Short.Tests C J} (P : N → Prop)
    (q : Short.Task E A.zero (fun i j => A.succ i = j) (fun n => ∀ m, A.lt m n → P m))
    (advance : ∀ n, (∀ m, A.lt m n → P m) → P n) (x : N) : P x := by
  apply advance x
  refine Short.induce q ?_ ?_ x
  · intro m hm
    exact False.elim (first h many m hm)
  · rintro i j rfl prev m hm
    rcases (step h many m i).mp hm with lt | eq
    · exact prev _ lt
    · subst m
      exact advance i prev

theorem inside {E : Short.Tests C J} (P : N → Prop)
    (q : Short.Task E A.zero (fun i j => A.succ i = j) P)
    (base : P A.zero) (advance : ∀ n, P n → P (A.succ n)) :
    ∀ n, P n := by
  refine Short.induce q base ?_
  rintro i j rfl pi
  exact advance i pi
end Order

#print axioms Order.strong
#check Trials.NumberSlot.extend
#print axioms Trials.NumberSlot.extend
#print axioms Trials.forced
#print axioms jointStable
end LTF.F
