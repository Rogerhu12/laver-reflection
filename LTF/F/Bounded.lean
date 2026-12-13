import Std

namespace LTF.F.Bounded

variable {N R : Type}

/-- Every realization at each sufficiently late finite stage. -/
def Stable (run : Nat → R → Prop) (P : R → Prop) : Prop :=
  ∃ n, ∀ k, n ≤ k → ∀ r, run k r → P r

variable {run : Nat → R → Prop} {P Q S U : R → Prop}

theorem always (h : ∀ r, P r) : Stable run P :=
  ⟨0, fun _ _ r _ => h r⟩

theorem both (hp : Stable run P) (hq : Stable run Q)
    (f : ∀ r, P r → Q r → S r) : Stable run S := by
  obtain ⟨m, hm⟩ := hp
  obtain ⟨n, hn⟩ := hq
  exact ⟨max m n, fun k hk r hr =>
    f r (hm k (Nat.le_trans (Nat.le_max_left _ _) hk) r hr)
      (hn k (Nat.le_trans (Nat.le_max_right _ _) hk) r hr)⟩

theorem joint (hp : Stable run P) (hq : Stable run Q) :
    Stable run (fun r => P r ∧ Q r) :=
  both hp hq (fun _ a b => ⟨a,b⟩)

theorem three (hp : Stable run P) (hq : Stable run Q) (hs : Stable run S)
    (f : ∀ r, P r → Q r → S r → U r) : Stable run U :=
  both (joint hp hq) hs (fun r h => f r h.1 h.2)

theorem batch {I : Type} (f : I → R → Prop) (h : ∀ i, Stable run (f i))
    (xs : List I) : Stable run (fun r => ∀ i ∈ xs, f i r) := by
  induction xs with
  | nil => exact always (by simp)
  | cons x xs ih =>
    refine both (h x) ih ?_
    intro r hx ht i hi
    rcases List.mem_cons.mp hi with e | e
    · exact e.symm ▸ hx
    · exact ht i e

structure Ops (N : Type) where
  zero : N
  succ : N → N
  add : N → N → N
  mul : N → N → N
  pow : N → N → N
  lt : N → N → Prop

def std : Ops Nat := ⟨0, Nat.succ, (· + ·), (· * ·), (· ^ ·), (· < ·)⟩

inductive Tm where
  | var (i : Nat)
  | zero
  | succ (t : Tm)
  | add (t u : Tm)
  | mul (t u : Tm)
  | pow (t u : Tm)

inductive B where
  | eq (t u : Tm)
  | lt (t u : Tm)
  | neg (p : B)
  | conj (p q : B)
  | bex (t : Tm) (p : B)

def push (x : N) (e : Nat → N) : Nat → N
  | 0 => x
  | i+1 => e i

theorem map_push (f : N → Nat) (x : N) (e : Nat → N) :
    f ∘ push x e = push (f x) (f ∘ e) := by
  funext i
  cases i <;> rfl

def term (A : Ops N) (e : Nat → N) : Tm → N
  | .var i => e i
  | .zero => A.zero
  | .succ t => A.succ (term A e t)
  | .add t u => A.add (term A e t) (term A e u)
  | .mul t u => A.mul (term A e t) (term A e u)
  | .pow t u => A.pow (term A e t) (term A e u)

def truth (A : Ops N) : B → (Nat → N) → Prop
  | .eq t u, e => term A e t = term A e u
  | .lt t u, e => A.lt (term A e t) (term A e u)
  | .neg p, e => ¬ truth A p e
  | .conj p q, e => truth A p e ∧ truth A q e
  | .bex t p, e => ∃ x, A.lt x (term A e t) ∧ truth A p (push x e)

/-- Values outside the finite named domain at an early stage are immaterial. -/
structure Laws (A : Ops N) (run : Nat → R → Prop) (v : R → N → Nat) : Prop where
  zero : Stable run (fun r => v r A.zero = 0)
  succ : ∀ x, Stable run (fun r => v r (A.succ x) = Nat.succ (v r x))
  add : ∀ x y, Stable run (fun r => v r (A.add x y) = v r x + v r y)
  mul : ∀ x y, Stable run (fun r => v r (A.mul x y) = v r x * v r y)
  pow : ∀ x y, Stable run (fun r => v r (A.pow x y) = v r x ^ v r y)
  eq : ∀ x y, Stable run (fun r => (v r x = v r y ↔ x = y))
  lt : ∀ x y, Stable run (fun r => (v r x < v r y ↔ A.lt x y))
  task : ∀ (t : Tm) (p : B) (e : Nat → N) (w : N), ∃ i,
    Stable run (fun r =>
      v r w = term std (v r ∘ e) t →
      truth std (.bex t p) (v r ∘ e) →
      v r i < v r w ∧ truth std p (v r ∘ push i e))

variable {A : Ops N} {v : R → N → Nat}

theorem term_ok (h : Laws A run v) (e : Nat → N) (t : Tm) :
    Stable run (fun r => v r (term A e t) = term std (v r ∘ e) t) := by
  induction t with
  | var i => exact always (fun _ => rfl)
  | zero => exact h.zero
  | succ t ih =>
    exact both (h.succ (term A e t)) ih
      (fun _ hs ht => hs.trans (congrArg Nat.succ ht))
  | add t u ht hu =>
    refine three (h.add (term A e t) (term A e u)) ht hu ?_
    intro r hz hx hy
    rw [hx, hy] at hz
    exact hz
  | mul t u ht hu =>
    refine three (h.mul (term A e t) (term A e u)) ht hu ?_
    intro r hz hx hy
    rw [hx, hy] at hz
    exact hz
  | pow t u ht hu =>
    refine three (h.pow (term A e t) (term A e u)) ht hu ?_
    intro r hz hx hy
    rw [hx, hy] at hz
    exact hz

theorem transfer (h : Laws A run v) (e : Nat → N) (p : B) :
    Stable run (fun r => (truth std p (v r ∘ e) ↔ truth A p e)) := by
  induction p generalizing e with
  | eq t u =>
    refine three (h.eq (term A e t) (term A e u)) (term_ok h e t) (term_ok h e u) ?_
    intro r he ht hu
    rw [ht, hu] at he
    exact he
  | lt t u =>
    refine three (h.lt (term A e t) (term A e u)) (term_ok h e t) (term_ok h e u) ?_
    intro r he ht hu
    rw [ht, hu] at he
    exact he
  | neg p ih =>
    exact both (ih e) (ih e) (fun _ hp _ => not_congr hp)
  | conj p q ih jh =>
    exact both (ih e) (jh e) (fun _ hp hq => and_congr hp hq)
  | bex t p ih =>
    let w := term A e t
    have hw : Stable run (fun r => v r w = term std (v r ∘ e) t) := term_ok h e t
    by_cases yes : truth A (.bex t p) e
    · obtain ⟨x, hx, hp⟩ := yes
      refine three (h.lt x w) hw (ih (push x e)) ?_
      intro r hl hv hs
      rw [hv] at hl
      rw [map_push] at hs
      exact ⟨fun _ => ⟨x, hx, hp⟩, fun _ => ⟨v r x, hl.mpr hx, hs.mpr hp⟩⟩
    · obtain ⟨i, hi⟩ := h.task t p e w
      refine three hi hw (joint (h.lt i w) (ih (push i e))) ?_
      intro r trigger hv pair
      constructor
      · intro ht
        obtain ⟨hl, hs⟩ := trigger hv ht
        exact ⟨i, pair.1.mp hl, pair.2.mp hs⟩
      · intro hbad
        exact False.elim (yes hbad)

def numeral (A : Ops N) : Nat → N
  | 0 => A.zero
  | n+1 => A.succ (numeral A n)

theorem numeral_ok (h : Laws A run v) (n : Nat) :
    Stable run (fun r => v r (numeral A n) = n) := by
  induction n with
  | zero => exact h.zero
  | succ n ih =>
    exact both (h.succ (numeral A n)) ih
      (fun _ hs hn => hs.trans (congrArg Nat.succ hn))

theorem recover (h : Laws A run v) (many : ∀ k, ∃ r, run k r)
    (size : R → Nat) (bound : ∀ x, Stable run (fun r => v r x < size r))
    (p : B) (e : Nat → N) (hp : truth A p e)
    (params : List Nat) (names : List N) (n : Nat) :
    ∃ k, n ≤ k ∧ ∃ r, run k r ∧ truth std p (v r ∘ e) ∧
      (∀ a ∈ params, v r (numeral A a) = a) ∧
      (∀ x ∈ names, v r x < size r) := by
  have hp' := batch (fun a r => v r (numeral A a) = a) (numeral_ok h) params
  have hn := batch (fun x r => v r x < size r) bound names
  obtain ⟨m, hm⟩ := joint (transfer h e p) (joint hp' hn)
  obtain ⟨r, hr⟩ := many (max n m)
  have hs := hm (max n m) (Nat.le_max_right _ _) r hr
  exact ⟨max n m, Nat.le_max_left _ _, r, hr, hs.1.mpr hp, hs.2⟩

#check recover
#print axioms transfer
#print axioms recover

end LTF.F.Bounded
