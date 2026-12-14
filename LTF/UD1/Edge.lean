import LTF.UD1.LinkUnique

/-! Elementary substitution at the three external slots of a
node. Equality is transported in the object calculus. No arithmetic
unique-existence axiom is required just to name an operand. -/
namespace LTF.UD1.Edge
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open GraphLink (Kind edge)
open LinkUnique (outside)

variable {Γ : List Formula} {x y z : Nat}

def flip (e : Seq Γ (eq x y)) : Seq Γ (eq y x) := by
  by_cases h : y = x
  · subst y
    exact e
  have n : Seq (neg (eq y x)::Γ) (neg (eq y x)) := Seq.top
  have t : Seq (neg (eq y x)::Γ) (neg (eq y y)) := by
    simpa [change,h] using eqMove e.weak n rfl
  exact Seq.raa (Seq.ax (.refl y)) t

def chain (a : Seq Γ (eq x y)) (b : Seq Γ (eq y z)) : Seq Γ (eq x z) := by
  by_cases h : x = y
  · subst y
    exact b
  simpa [change,h] using eqMove b a rfl

def join (a : Seq Γ (eq x z)) (b : Seq Γ (eq y z)) : Seq Γ (eq x y) :=
  chain a (flip b)

def cross {a b : Nat} (m : Seq Γ (mem x y)) (p : Seq Γ (eq x a))
    (q : Seq Γ (eq y b)) (h : x ≠ y) (g : a ≠ y) : Seq Γ (mem a b) := by
  have t : Seq Γ (mem a y) := by simpa [change,Ne.symm h] using eqMove p m rfl
  simpa [change,g] using eqMove q t rfl

def valid (x y z a b c : Nat) := outside x ∧ outside y ∧ outside z ∧
  outside a ∧ outside b ∧ outside c

def inputs (k : Kind) (x y z a b c : Nat) := conj (edge k x y z)
  (conj (eq x a) (conj (eq y b) (eq z c)))

def transport {k : Kind} {a b c : Nat} (r : valid x y z a b c) :
    Rule (inputs k x y z a b c) (edge k a b c) := by
  let H := inputs k x y z a b c
  let Δ := [eq c 142,eq b 141,eq a 140,H]
  have h : Seq Δ H := Seq.top.weak.weak.weak
  have p := chain h.second.first (Seq.top.weak.weak : Seq Δ (eq a 140))
  have q := chain h.second.second.first (Seq.top.weak : Seq Δ (eq b 141))
  have s := chain h.second.second.second (Seq.top : Seq Δ (eq c 142))
  have t := (((h.first.spec.mp p).spec.mp q).spec.mp s)
  unfold valid outside at r
  have j := Seq.gen 142 t.intro (by simp [Fresh,H,inputs,edge,conj,occurs]; omega)
  have l := Seq.gen 141 j.intro (by simp [Fresh,H,inputs,edge,conj,occurs]; omega)
  exact (Seq.gen 140 l.intro (by simp [Fresh,H,inputs,edge,conj,occurs]; omega)).intro.proof

def move {k : Kind} {a b c : Nat} (u : Seq Γ (edge k x y z))
    (p : Seq Γ (eq x a)) (q : Seq Γ (eq y b)) (s : Seq Γ (eq z c))
    (r : valid x y z a b c) : Seq Γ (edge k a b c) :=
  (Seq.mp.liftTree (transport r)).mp (Seq.pair u (Seq.pair p (Seq.pair q s)))

def unique {k : Kind} {w : Nat} (law : Seq Γ (LinkUnique.law k))
    (a : Seq Γ (edge k x y z)) (b : Seq Γ (edge k x y w))
    (s : LinkUnique.external x y z w) : Seq Γ (eq z w) :=
  (Seq.mp.liftTree (LinkUnique.derive k s)).mp (Seq.pair law (Seq.pair a b))

def name {i : Nat} {p : Formula} (x : Nat) (d : Seq Γ (p.change i x))
    (h : p.allowed i x = true) : Seq Γ (ex i p) := by
  have n : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny d.weak (n.inst x h)

def bind {p q r : Formula} (i : Nat) (f : q.occurs i = false)
    (g : r.occurs i = false) (d : Rule (conj p q) r) :
    Rule (conj (ex i p) q) r := by
  let H := conj (ex i p) q
  have h : Seq [H] H := Seq.top
  have v : Seq [H] r := by
    apply Seq.obtainEx h.first _ (by simp [Fresh,H,conj,ex,occurs,f]) g
    exact (Seq.mp.liftTree d).mp (Seq.pair Seq.top h.second.weak)
  exact v.intro.proof

#print axioms transport
#print axioms unique

end LTF.UD1.Edge
