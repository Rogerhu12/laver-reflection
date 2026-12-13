import LTF.C.Height
import LTF.C.Transport

/-!
# The commuting square for an image graph

Expose the pair inside a single entry of J. Transfer that pair and its
membership in J independently along F. The resulting entry in K can
then be compared with the chosen value of K by functionality.
-/
namespace LTF.C.Hilbert.Lift
open Formula
open Descent (edge)

def F := 60
def J := 61
def K := 62
def x := 63
def y := 64
def u := 65
def v := 66
def w := 67

def ordered (t a b : Nat) := ex 8 (conj (singleton 8 a 10)
  (ex 9 (conj (Restriction.unordered 9 a b 11) (Restriction.unordered t 8 9 12))))

def item (t g a b : Nat) := conj (mem t g) (ordered t a b)

def facts := conj (edge J x y)
  (conj (edge F x u) (conj (edge F y v) (conj (edge F J K) (edge K u w))))

/-- Closure under ordered pairs and their preservation by F. -/
def pairs := all x (all y (all u (all v (imp (conj (edge F x u) (edge F y v))
  (all 3 (imp (ordered 3 x y) (ex 4 (conj (edge F 3 4) (ordered 4 u v)))))))))

/-- Only the forward atomic membership implication is needed. -/
def members := all J (all K (all 3 (all 4 (imp (conj (edge F J K) (edge F 3 4))
  (imp (mem 3 J) (mem 4 K))))))

def functional := all u (all v (all w (imp (conj (edge K u v) (edge K u w)) (eq v w))))
def laws := conj pairs (conj members functional)
def given := conj facts laws

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

/-- The name 7 is bound in every graph entry. Expose the old pair at 3,
so it remains available as an argument to the graph of F. -/
private def original : Seq [given] (ex 3 (item 3 J x y)) := by
  have h : Seq [given] (edge J x y) := Seq.top.first.first
  have a : Seq [all 3 (neg (item 3 J x y)),given] (all 3 (neg (item 3 J x y))) := Seq.top
  have d : Seq [all 3 (neg (item 3 J x y)),given] (neg (item 7 J x y)) := a.inst 7 (by decide)
  exact Seq.deny (Seq.gen 7 d (fresh (by decide))) h.weak

private def present {Γ : List Formula} (h : Seq Γ (item 4 K u v)) : Seq Γ (edge K u v) := by
  have z : Seq (all 7 (neg (item 7 K u v))::Γ) (all 7 (neg (item 7 K u v))) := Seq.top
  exact Seq.deny h.weak (z.inst 4 (by decide))

/-- The transported graph entry is obtained before using functionality. -/
def image : Tree (imp given (edge K u v)) := by
  have g : Seq [given] given := Seq.top
  have a := g.first.second
  have pairRule := g.second.first.spec.spec.spec.spec.mp (Seq.pair a.first a.second.first)
  have memRule := g.second.second.first.spec.spec.spec.spec
  have e : Seq [given] (edge K u v) := by
    apply Seq.obtainEx original _ (fresh (by decide)) (by decide)
    have t : Seq [item 3 J x y,given] (item 3 J x y) := Seq.top
    have liftPair := pairRule.spec.weak.mp t.second
    apply Seq.obtainEx liftPair _ (fresh (by decide)) (by decide)
    let out := conj (edge F 3 4) (ordered 4 u v)
    have s : Seq [out,item 3 J x y,given] out := Seq.top
    have r := memRule.weak.weak.mp (Seq.pair a.second.second.first.weak.weak s.first)
    exact present (Seq.pair (r.mp t.first.weak) s.second)
  exact e.intro.proof

/-- If y = J(x), u = F(x), v = F(y), K = F(J), w = K(u), then v = w. -/
def commute : Tree (imp given (eq 66 67)) := by
  have g : Seq [given] given := Seq.top
  have read := (Seq.mp.liftTree image).mp g
  have same := g.second.second.second.spec.spec.spec
  exact (same.mp (Seq.pair read g.first.second.second.second.second)).intro.proof

def sentence := closed (imp given (eq v w))
def closedSquare : Tree sentence := Tree.bindAll commute

end LTF.C.Hilbert.Lift
