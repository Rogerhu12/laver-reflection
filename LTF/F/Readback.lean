import LTF.F.Conditions
import LTF.F.Bounded
import LTF.F.Short

/-! Reading a block back at one realization. Standard-model layer. -/

namespace LTF.F
open Bounded

variable {R N C J : Type} {T : Trials R}

def Trials.Tasks.run (D : T.Tasks) (p : Cond) (hp : T.live p) (k : Nat) (r : R) :=
  T.realizes (D.stage p hp k).val k r

theorem Trials.Tasks.stable (D : T.Tasks) {p : Cond} {hp : T.live p} {a : Nat}
    (h : D.picked p hp a) : Stable (D.run p hp) (fun r => T.holds r a) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun _ le _ hr => hr.2.2 a (D.mono p hp le hn)⟩

theorem Trials.Tasks.many (D : T.Tasks) (p : Cond) (hp : T.live p) :
    ∀ k, ∃ r, D.run p hp k r := fun k => (D.stage p hp k).property k

/-- Only local decision, task and representative data. The arithmetic
operations are constructed from graphs, with no totality postulate. -/
structure Base (D : Short.Numbers N R) (run : Nat → R → Prop)
    (E : Short.Tests C J) where
  tasks : ∀ o x, Short.Task E D.z D.S (fun y => ∃ w, D.G o x y w)
  persists : ∀ a, D.pick a → Stable run a
  distinct : ∀ x y, x ≠ y → D.pick (fun r => D.v r x ≠ D.v r y)
  order : ∀ x y, D.pick (fun r => D.v r x < D.v r y) ∨
    D.pick (fun r => ¬ D.v r x < D.v r y)
  localTask : ∀ t p (e : Nat → N) w, ∃ i, D.pick (fun r =>
    D.v r w = term std (D.v r ∘ e) t →
    truth std (.bex t p) (D.v r ∘ e) →
    D.v r i < D.v r w ∧ truth std p (D.v r ∘ push i e))

namespace Base
variable {D : Short.Numbers N R} {run : Nat → R → Prop} {E : Short.Tests C J}
    (b : Base D run E)

noncomputable def ops : Ops N :=
  ⟨D.z, fun x => Classical.choose (D.successor x),
    fun x y => Classical.choose (D.total E b.tasks .add x y),
    fun x y => Classical.choose (D.total E b.tasks .mul x y),
    fun x y => Classical.choose (D.total E b.tasks .pow x y),
    fun x y => D.pick (fun r => D.v r x < D.v r y)⟩

theorem laws : Laws b.ops run D.v where
  zero := always D.zero
  succ x := b.persists _ (Classical.choose_spec (D.successor x))
  add x y := b.persists _ (Classical.choose_spec (D.total E b.tasks .add x y))
  mul x y := b.persists _ (Classical.choose_spec (D.total E b.tasks .mul x y))
  pow x y := b.persists _ (Classical.choose_spec (D.total E b.tasks .pow x y))
  eq x y := by
    by_cases h : x = y
    · subst y; exact always (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩)
    have hs := b.persists _ (b.distinct x y h)
    exact both hs hs (fun _ ne _ => ⟨fun e => (ne e).elim, fun e => (h e).elim⟩)
  lt x y := by
    by_cases h : b.ops.lt x y
    · have hs := b.persists (fun r => D.v r x < D.v r y) h
      exact both hs hs (fun _ lt _ => ⟨fun _ => h, fun _ => lt⟩)
    have hs := b.persists _ ((b.order x y).resolve_left h)
    exact both hs hs (fun _ no _ => ⟨fun e => (no e).elim, fun e => (h e).elim⟩)
  task t p e w := by
    obtain ⟨i, hi⟩ := b.localTask t p e w
    exact ⟨i, b.persists _ hi⟩

end Base

/-- Innermost variable first. The unused part is filled with zero. -/
def env (z : N) : List N → Nat → N
  | [] => fun _ => z
  | a :: as => push a (env z as)

theorem env_map (v : N → Nat) (z : N) (xs : List N) :
    v ∘ env z xs = env (v z) (xs.map v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [env, map_push, ih, List.map_cons, env]

def block (A : Ops N) (p : B) : Nat → (Nat → N) → Prop
  | 0, e => truth A p e
  | k+1, e => ∃ x, block A p k (push x e)

theorem unpack {A : Ops N} {p : B} {k : Nat} {as : List N}
    (h : block A p k (env A.zero as)) :
    ∃ ys : List N, ys.length = k ∧ truth A p (env A.zero (ys ++ as)) := by
  induction k generalizing as with
  | zero => exact ⟨[], rfl, h⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨ys,hy,ht⟩ := ih (as := x :: as) hx
    exact ⟨ys ++ [x], by simp [hy], by simpa only [List.append_assoc, List.cons_append,
      List.nil_append] using ht⟩

def Hit (p : B) (k : Nat) (as : List Nat) (s : Nat) : Prop :=
  ∃ ys : List Nat, ys.length = k ∧ (∀ y ∈ ys, y < s) ∧ truth std p (env 0 (ys ++ as))

theorem readback {A : Ops N} {run : Nat → R → Prop} {v : R → N → Nat}
    (laws : Laws A run v) (many : ∀ k, ∃ r, run k r)
    (size : R → Nat) (bound : ∀ x, Stable run (fun r => v r x < size r))
    (p : B) (k : Nat) (as : List Nat)
    (h : block A p k (env A.zero (as.map (numeral A)))) (n : Nat) :
    ∃ j, n ≤ j ∧ ∃ r, run j r ∧ Hit p k as (size r) := by
  obtain ⟨ys, len, ht⟩ := unpack h
  obtain ⟨j, hj, r, hr, ok, pars, vals⟩ :=
    recover laws many size bound p _ ht (0 :: as) ys n
  have zero : v r A.zero = 0 := pars 0 (by simp)
  have fix : (as.map (numeral A)).map (v r) = as := by
    rw [List.map_map]
    have aux (l : List Nat) (hl : ∀ i ∈ l, v r (numeral A i) = i) :
        l.map (v r ∘ numeral A) = l := by
      induction l with
      | nil => rfl
      | cons x l ih =>
        rw [List.map_cons, Function.comp_apply, hl x (by simp), ih (fun i hi => hl i (by simp [hi]))]
    exact aux as (fun i hi => pars i (by simp [hi]))
  rw [env_map, zero, List.map_append, fix] at ok
  refine ⟨j, hj, r, hr, ys.map (v r), by simp [len], ?_, ok⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact vals x hx

theorem noFailure {D : Short.Numbers N R} {E : Short.Tests C J}
    (jobs : T.Tasks) {initial : Cond} {hp : T.live initial}
    (b : Base D (jobs.run initial hp) E)
    (size : R → Nat) (bound : ∀ x, Stable (jobs.run initial hp) (fun r => D.v r x < size r))
    (p : B) (k : Nat) (as : List Nat)
    (bad : ∀ r, T.good r → ¬ Hit p k as (size r))
    (h : block b.ops p k (env b.ops.zero (as.map (numeral b.ops)))) : False := by
  obtain ⟨_, _, r, hr, hit⟩ :=
    readback b.laws (jobs.many initial hp) size bound p k as h 0
  exact bad r hr.1 hit

#check readback
#check noFailure
#print axioms Base.laws
#print axioms readback
#print axioms noFailure
end LTF.F
