import Std

/-!
# Pure set theory for finite proofs

The output is a Hilbert tree in Type. It has no hypotheses, context rules
or semantic inference rules. Variables carry natural
number names, including at binders. A backend can interpret a completed
tree by supplying the three operations in Tree.fold.
-/
namespace LTF.C.Hilbert

inductive Formula where
  | eq : Nat → Nat → Formula
  | mem : Nat → Nat → Formula
  | neg : Formula → Formula
  | imp : Formula → Formula → Formula
  | all : Nat → Formula → Formula
  deriving Repr, DecidableEq

namespace Formula

def conj (p q : Formula) := neg (imp p (neg q))
def iff (p q : Formula) := conj (imp p q) (imp q p)
def ex (v : Nat) (p : Formula) := neg (all v (neg p))

def occurs (x : Nat) : Formula → Bool
  | .eq i j | .mem i j => x == i || x == j
  | .neg p => occurs x p
  | .imp p q => occurs x p || occurs x q
  | .all i p => x != i && occurs x p

def allowed (x y : Nat) : Formula → Bool
  | .eq _ _ | .mem _ _ => true
  | .neg p => allowed x y p
  | .imp p q => allowed x y p && allowed x y q
  | .all i p => i == x || ((i != y || !p.occurs x) && allowed x y p)

def change (x y : Nat) : Formula → Formula
  | .eq i j => eq (if i = x then y else i) (if j = x then y else j)
  | .mem i j => mem (if i = x then y else i) (if j = x then y else j)
  | .neg p => neg (change x y p)
  | .imp p q => imp (change x y p) (change x y q)
  | .all i p => all i (if i = x then p else change x y p)

@[simp] theorem change_same (x : Nat) (p : Formula) : p.change x x = p := by
  induction p <;> simp_all [change]

theorem self_allowed (x : Nat) (p : Formula) : p.allowed x x = true := by
  induction p with
  | all i p ih => by_cases h : i = x <;> simp [allowed,h,ih]
  | _ => simp_all [allowed]

def bound : Formula → Nat
  | .eq i j | .mem i j => max i j + 1
  | .neg p => p.bound
  | .imp p q => max p.bound q.bound
  | .all i p => max (i+1) p.bound

def bind (p : Formula) : Nat → Formula
  | 0 => p
  | i+1 => if p.occurs i then all i (bind p i) else bind p i

def closed (p : Formula) := p.bind p.bound

/-- The two new names are larger than every name in the matrix. -/
def domain (p : Formula) := p.bound + 2
def subset (p : Formula) := p.domain + 1

def defining (p : Formula) :=
  all 0 (iff (mem 0 p.subset) (conj (mem 0 p.domain) p))

def separate (p : Formula) := closed (all p.domain (ex p.subset p.defining))

def memberMin (z : Nat) := conj (mem 1 z) (all 2 (imp (mem 2 1) (neg (mem 2 z))))

def regularAt (z : Nat) := imp (neg (all 7 (neg (mem 7 z)))) (ex 1 (memberMin z))

def regular := all 0 (regularAt 0)

def extensionality :=
  all 0 (all 1 (imp (all 2 (iff (mem 2 0) (mem 2 1))) (eq 0 1)))

def succAt (x y : Nat) :=
  all 7 (iff (mem 7 y) (imp (neg (mem 7 x)) (eq 7 x)))

def infinite := ex 6 (conj (ex 4 (conj (all 7 (neg (mem 7 4))) (mem 4 6)))
  (all 4 (imp (mem 4 6) (ex 5 (conj (succAt 4 5) (mem 5 6))))))

def pairing := all 0 (all 1 (ex 2
  (all 3 (iff (mem 3 2) (imp (neg (eq 3 0)) (eq 3 1))))))

def unionAx := all 0 (ex 1 (all 2
  (iff (mem 2 1) (ex 3 (conj (mem 3 0) (mem 2 3))))))

def powerAx := all 0 (ex 1 (all 2
  (iff (mem 2 1) (all 3 (imp (mem 3 2) (mem 3 0))))))

def functionalAt (p : Formula) :=
  let t := p.bound + 4
  ex 1 (conj p (ex t (conj (eq t 1) (all 1 (imp p (eq 1 t))))))

def imageAx (p : Formula) := closed (all p.domain (imp
  (all 0 (imp (mem 0 p.domain) p.functionalAt))
  (ex p.subset (all 1 (iff (mem 1 p.subset) (ex 0 (conj (mem 0 p.domain) p)))))))

end Formula

open Formula

/-- All leaves are instances of primitive Hilbert axiom schemes or the
specified closed ZF axioms. There is deliberately no leaf for a proposition
supplied as an arbitrary Lean assumption. -/
inductive Leaf : Formula → Type
  | const (p q) : Leaf (imp p (imp q p))
  | apply (r p q) : Leaf (imp (imp r (imp p q)) (imp (imp r p) (imp r q)))
  | classic (p q) : Leaf (imp (imp (neg q) (neg p)) (imp p q))
  | instanceOf (i j p) (safe : allowed i j p = true) :
      Leaf (imp (all i p) (p.change i j))
  | distribute (i p q) (side : occurs i p = false) :
      Leaf (imp (all i (imp p q)) (imp p (all i q)))
  | refl (x) : Leaf (eq x x)
  | eqChange (x y p) (ok : allowed x y p = true) :
      Leaf (imp (eq x y) (imp p (p.change x y)))
  | ext : Leaf extensionality
  | empty : Leaf (ex 0 (all 7 (neg (mem 7 0))))
  | pair : Leaf pairing
  | union : Leaf unionAx
  | power : Leaf powerAx
  | infinity : Leaf infinite
  | replacement (p : Formula) : Leaf p.imageAx
  | foundation : Leaf regular
  | separation (p : Formula) : Leaf p.separate

inductive Tree : Formula → Type
  | leaf {p} : Leaf p → Tree p
  | mp {p q} : Tree (imp p q) → Tree p → Tree q
  | generalize (x) {p} : Tree p → Tree (all x p)

namespace Tree

/-- For a verified tape backend choose Out p to consist of tapes together
with proofs that the checker accepts the translated p. -/
def fold {Out : Formula → Type} (single : ∀ {p}, Leaf p → Out p)
    (applyMP : ∀ {p q}, Out (imp p q) → Out p → Out q)
    (applyGen : ∀ x {p}, Out p → Out (all x p)) {p} (t : Tree p) : Out p :=
  match t with
  | .leaf h => single h
  | .mp d e => applyMP (fold single applyMP applyGen d) (fold single applyMP applyGen e)
  | .generalize x d => applyGen x (fold single applyMP applyGen d)

def specSelf {x p} (d : Tree (all x p)) : Tree p :=
  (change_same x p) ▸ (mp (leaf (.instanceOf x x p (self_allowed x p))) d)

def omitBind (p : Formula) (n : Nat) (d : Tree (p.bind n)) : Tree p := by
  induction n with
  | zero => exact d
  | succ n ih =>
    rw [Formula.bind] at d
    split at d
    · exact ih d.specSelf
    · exact ih d

def bindAll {p} (d : Tree p) : Tree p.closed := by
  unfold closed
  generalize p.bound = n
  induction n with
  | zero => exact d
  | succ n ih =>
    rw [Formula.bind]
    split
    · exact generalize n ih
    · exact ih

end Tree

/-- Encode a finite context by nested implications, with the newest
hypothesis as the innermost antecedent. -/
def wrap : List Formula → Formula → Formula
  | [], p => p
  | a::Γ, p => wrap Γ (imp a p)

def Fresh (i : Nat) (Γ : List Formula) := ∀ p, p ∈ Γ → p.occurs i = false

theorem Fresh.cons {i p Γ} (hf : Fresh i Γ) (h : occurs i p = false) :
    Fresh i (p::Γ) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|m
  · exact h
  · exact hf q m

structure Seq (Γ : List Formula) (p : Formula) where
  proof : Tree (wrap Γ p)

namespace Seq

variable {Γ : List Formula} {p q r : Formula} {i j : Nat}

def intro (h : Seq (p::Γ) q) : Seq Γ (imp p q) := ⟨h.proof⟩

def mp {Γ : List Formula} {p q : Formula} (u : Seq Γ (imp p q)) (v : Seq Γ p) : Seq Γ q :=
  match Γ with
  | [] => ⟨Tree.mp u.proof v.proof⟩
  | a::Δ =>
    let s : Seq Δ (imp (imp a (imp p q)) (imp (imp a p) (imp a q))) :=
      liftTree (.leaf (.apply a p q))
    ⟨(mp (mp s u.intro) v.intro).proof⟩
where
  liftTree {Δ : List Formula} {t : Formula} (d : Tree t) : Seq Δ t :=
    match Δ with
    | [] => ⟨d⟩
    | a::δ => ⟨(liftTree (Δ := δ) (Tree.mp (.leaf (.const t a)) d)).proof⟩

def ax (h : Leaf p) : Seq Γ p := mp.liftTree (.leaf h)

def weak (h : Seq Γ p) : Seq (q::Γ) p := ⟨((ax (.const p q)).mp h).proof⟩

def self (p : Formula) : Seq Γ (imp p p) :=
  ((ax (.apply p (imp p p) p)).mp (ax (.const p (imp p p)))).mp (ax (.const p p))

def top : Seq (p::Γ) p := ⟨(self (Γ:=Γ) p).proof⟩

def gen {Γ : List Formula} {p : Formula} (x : Nat) (h : Seq Γ p) (fresh : Fresh x Γ) : Seq Γ (all x p) :=
  match Γ with
  | [] => ⟨Tree.generalize x h.proof⟩
  | a::_Δ =>
    let d := gen x h.intro (fun _ m => fresh _ (List.mem_cons_of_mem _ m))
    ⟨((ax (.distribute x a p (fresh _ List.mem_cons_self))).mp d).proof⟩

def inst (h : Seq Γ (all i p)) (j : Nat) (safe : p.allowed i j = true) :
    Seq Γ (p.change i j) := (ax (.instanceOf i j p safe)).mp h

def spec (h : Seq Γ (all i p)) : Seq Γ p :=
  (change_same i p) ▸ h.inst i (self_allowed i p)

def boom (h : Seq Γ p) (n : Seq Γ (neg p)) : Seq Γ q :=
  ((ax (.classic p q)).mp ((ax (.const (neg p) (neg q))).mp n)).mp h

def raa (h : Seq (neg p::Γ) q) (n : Seq (neg p::Γ) (neg q)) : Seq Γ p :=
  let t := imp p p
  ((ax (.classic t p)).mp (intro (boom h n))).mp (self p)

def dne (d : Seq Γ (neg (neg p))) : Seq Γ p := raa top d.weak

def deny (h : Seq (p::Γ) q) (n : Seq (p::Γ) (neg q)) : Seq Γ (neg p) :=
  raa (h.intro.weak.mp (dne top)) (n.intro.weak.mp (dne top))

def pair (h : Seq Γ p) (k : Seq Γ q) : Seq Γ (conj p q) :=
  deny k.weak (top.mp h.weak)

def first (d : Seq Γ (conj p q)) : Seq Γ p :=
  raa (intro (boom top top.weak)) d.weak

def second (d : Seq Γ (conj p q)) : Seq Γ q :=
  raa (intro top.weak) d.weak

def witness (x : Nat) (d : Seq Γ p) : Seq Γ (ex x p) :=
  deny d.weak (spec top)

def obtainEx (h : Seq Γ (ex i p)) (d : Seq (p::Γ) q)
    (fr : Fresh i Γ) (fv : q.occurs i = false) : Seq Γ q :=
  let n : Seq (neg q::Γ) (neg p) :=
    deny (d.intro.weak.weak.mp top) top.weak
  raa (gen i n (fr.cons fv)) h.weak

end Seq
end LTF.C.Hilbert
