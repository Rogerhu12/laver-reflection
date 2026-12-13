import Std

namespace LTF.F.Signs

/-- Pure relational syntax. Index zero is the most recent binder. -/
inductive Raw : Nat → Type where
  | atom {n : Nat} : Nat → List (Fin n) → Raw n
  | neg {n : Nat} : Raw n → Raw n
  | both {n : Nat} : Raw n → Raw n → Raw n
  | ex {n : Nat} : Raw (n+1) → Raw n

variable {V : Type} {n m : Nat}

def push (x : V) (ρ : Fin n → V) : Fin (n+1) → V := Fin.cases x ρ

def under (σ : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (fun i => (σ i).succ)

def sub {n m : Nat} (σ : Fin n → Fin m) : Raw n → Raw m
  | .atom r xs => .atom r (xs.map σ)
  | .neg p => .neg (sub σ p)
  | .both p q => .both (sub σ p) (sub σ q)
  | .ex p => .ex (sub (under σ) p)

theorem push_under (σ : Fin n → Fin m) (ρ : Fin m → V) (x : V) :
    push x ρ ∘ under σ = push x (ρ ∘ σ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [push, under]

/-- Local tasks and finite incompatibilities, before defining satisfaction. -/
structure Diagram (V : Type) where
  mark : {n : Nat} → Raw n → (Fin n → V) → Bool → Prop
  deny : {n : Nat} → Raw n → (Fin n → V) → Bool → Prop
  rel : Nat → List V → Prop
  total : ∀ {n} (p : Raw n) ρ, mark p ρ true ∨ mark p ρ false
  oppose : ∀ {n} {p : Raw n} {ρ}, mark p ρ true → deny p ρ false
  clash : ∀ {n} {p : Raw n} {ρ}, deny p ρ false → mark p ρ false → False
  atom : ∀ {n} (r : Nat) (xs : List (Fin n)) ρ,
    mark (.atom r xs) ρ true ↔ rel r (xs.map ρ)
  flip : ∀ {n} (p : Raw n) ρ, mark (.neg p) ρ true ↔ mark p ρ false
  splitPos : ∀ {n} {p q : Raw n} {ρ}, mark (.both p q) ρ true →
    mark p ρ true ∧ mark q ρ true
  splitBlock : ∀ {n} {p q : Raw n} {ρ}, mark (.both p q) ρ false →
    deny p ρ false → deny q ρ false → False
  pick : ∀ {n} {p : Raw (n+1)} {ρ}, mark (.ex p) ρ true →
    ∃ x, mark p (push x ρ) true
  exBlock : ∀ {n} {p : Raw (n+1)} {ρ}, mark (.ex p) ρ false →
    ∀ x, deny p (push x ρ) false → False

namespace Diagram
variable (D : Diagram V)

def sat (p : Raw n) (ρ : Fin n → V) : Prop := D.mark p ρ true

theorem neg_rule (p : Raw n) (ρ : Fin n → V) :
    D.sat (.neg p) ρ ↔ ¬ D.sat p ρ := by
  unfold sat
  rw [D.flip]
  exact ⟨fun hn hp => D.clash (D.oppose hp) hn, (D.total p ρ).resolve_left⟩

theorem both_rule (p q : Raw n) (ρ : Fin n → V) :
    D.sat (.both p q) ρ ↔ D.sat p ρ ∧ D.sat q ρ := by
  unfold sat
  refine ⟨D.splitPos, ?_⟩
  rintro ⟨hp,hq⟩
  exact (D.total (.both p q) ρ).resolve_right
    (fun hn => D.splitBlock hn (D.oppose hp) (D.oppose hq))

theorem ex_rule (p : Raw (n+1)) (ρ : Fin n → V) :
    D.sat (.ex p) ρ ↔ ∃ x, D.sat p (push x ρ) := by
  unfold sat
  refine ⟨D.pick, ?_⟩
  rintro ⟨x,hx⟩
  exact (D.total (.ex p) ρ).resolve_right (fun hn => D.exBlock hn x (D.oppose hx))

theorem sat_sub (p : Raw n) (σ : Fin n → Fin m) (ρ : Fin m → V) :
    D.sat (sub σ p) ρ ↔ D.sat p (ρ ∘ σ) := by
  induction p generalizing m with
  | atom r xs => simp only [sub, sat, D.atom, List.map_map]
  | neg p ih => rw [sub, D.neg_rule, D.neg_rule, ih]
  | both p q ih jh => rw [sub, D.both_rule, D.both_rule, ih, jh]
  | ex p ih =>
    rw [sub, D.ex_rule, D.ex_rule]
    apply exists_congr
    intro x
    rw [ih, push_under]

end Diagram

structure Claim (V : Type) where
  arity : Nat
  formula : Raw arity
  env : Fin arity → V
  sign : Bool

/-- Both readings land at the same target column. -/
structure Edge (V : Type) where
  width : Nat
  act : V → Fin width
  extend : V → Fin width
  test : {n : Nat} → Raw n → (Fin n → Fin width) → Bool → Prop
  coherent : ∀ {n} {p : Raw n} {ρ s t}, test p ρ s → test p ρ t → s = t

def Edge.carries (e : Edge V) (c : Claim V) : Prop :=
  e.test c.formula (e.act ∘ c.env) c.sign ∧
  e.test c.formula (e.extend ∘ c.env) c.sign

/-- One finite realization of the selected claims and the indicated pairs. -/
def Covers (D : Diagram V) (h : V → V) : Prop :=
  ∀ (cs : List (Claim V)) {m : Nat} (xs : Fin m → V),
    (∀ c ∈ cs, D.mark c.formula c.env c.sign) →
    ∃ e : Edge V, (∀ c ∈ cs, e.carries c) ∧ ∀ i, e.act (xs i) = e.extend (h (xs i))

variable {D : Diagram V} {h : V → V}

theorem agree (C : Covers D h) (p : Raw n) (ρ : Fin n → V) {s t : Bool}
    (hs : D.mark p ρ s) (ht : D.mark p (h ∘ ρ) t) : s = t := by
  let a : Claim V := ⟨n,p,ρ,s⟩
  let b : Claim V := ⟨n,p,h ∘ ρ,t⟩
  obtain ⟨e, he, hx⟩ := C [a,b] ρ (by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hs
    · exact ht)
  have ha : e.test p (e.act ∘ ρ) s := (he a (by simp)).1
  have hb : e.test p (e.extend ∘ (h ∘ ρ)) t := (he b (by simp)).2
  have eq : e.act ∘ ρ = e.extend ∘ (h ∘ ρ) := funext hx
  rw [eq] at ha
  exact e.coherent ha hb

theorem elementary (C : Covers D h) (p : Raw n) (ρ : Fin n → V) :
    D.sat p ρ ↔ D.sat p (h ∘ ρ) := by
  unfold Diagram.sat
  constructor
  · intro hp
    apply (D.total p (h ∘ ρ)).resolve_right
    intro hn
    cases agree C p ρ hp hn
  · intro hp
    apply (D.total p ρ).resolve_right
    intro hn
    cases agree C p ρ hn hp

#check Diagram.sat_sub
#print axioms Diagram.sat_sub
#check elementary
#print axioms elementary

end LTF.F.Signs
