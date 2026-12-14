import LTF.UG3.Inward
import LTF.C.Lift

/-! Absoluteness of a graph entry in a transitive rank. Both
    intermediate sets are elements of the pair. No additional
    closure principle on the rank is needed. -/
namespace LTF.UG3.Inward
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Descent (edge)
open Restriction (unordered)
open Relativize (Same rel)
set_option maxRecDepth 8192

private def outside := unordered 7 8 9 12
private def first : Rule outside (mem 8 7) := by
  have t : Seq [outside] outside := Seq.top
  have a : Seq [outside] (iff (mem 8 7) (imp (neg (eq 8 8)) (eq 8 9))) :=
    t.inst 8 (by decide)
  exact (a.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 8)) Seq.top))).intro.proof

private def second : Rule outside (mem 9 7) := by
  have t : Seq [outside] outside := Seq.top
  have a : Seq [outside] (iff (mem 9 7) (imp (neg (eq 9 8)) (eq 9 9))) :=
    t.inst 9 (by decide)
  exact (a.second.mp (Seq.intro (Seq.ax (.refl 9)))).intro.proof

def ambient (r : Nat) := conj (Endpoint.trans r) (transitive r)
def args (r g x y : Nat) :=
  conj (ambient r) (conj (mem g r) (conj (mem x r) (mem y r)))
def outer (r g x y : Nat) := [mem 7 g,mem 7 r,args r g x y]
def middle (r g x y : Nat) := singleton 8 x 10 :: mem 8 r :: outer r g x y
def inner (r g x y : Nat) := unordered 9 x y 11 :: mem 9 r :: middle r g x y
def clear (i : Nat) (Γ : List Formula) := Γ.all (fun p => !p.occurs i)

structure Room (r g x y : Nat) : Prop where
  h : r ≠ 40
  k : r ≠ 41
  m : r ≠ 1
  n : r ≠ 2
  a : r ≠ 9
  b : r ≠ 10
  c : r ≠ 11
  d : r ≠ 12
  atPair : clear 7 [args r g x y] = true
  left : clear 8 (outer r g x y) = true
  right : clear 9 (middle r g x y) = true
  witness : clear 9 (conj (singleton 8 x 10) (ex 9 (conj (unordered 9 x y 11) outside)) :: outer r g x y) = true
  one : clear 10 (mem 8 r :: outer r g x y) = true
  two : clear 11 (mem 9 r :: middle r g x y) = true
  both : clear 12 (inner r g x y) = true

variable {r g x y : Nat}
private theorem fresh {i Γ} (f : clear i Γ = true) : Fresh i Γ := by
  intro p h
  simpa using List.all_eq_true.mp f p h

private def twoSets (a : Room r g x y) (u : Space (middle r g x y) r) :
    Same (middle r g x y) r (ex 9 (conj (unordered 9 x y 11) outside)) := by
  let Γ := middle r g x y
  have h : Seq Γ (args r g x y) := Seq.top.weak.weak.weak.weak
  have p : Seq Γ (mem 7 r) := Seq.top.weak.weak.weak
  have t : Seq Γ (mem 8 r) := Seq.top.weak
  have b : Seq Γ (imp (conj (unordered 9 x y 11) outside) (mem 9 r)) :=
    Seq.intro ((u.down p).weak.mp ((Seq.mp.liftTree second).mp Seq.top.second))
  have z : Same (mem 9 r::Γ) r (unordered 9 x y 11) :=
    unorderedTest u.weak Seq.top h.second.second.first.weak h.second.second.second.weak
      a.c (fresh a.two)
  have q : Same (inner r g x y) r outside :=
    unorderedTest u.weak.weak p.weak.weak t.weak.weak Seq.top.weak a.d (fresh a.both)
  exact Relativize.underEx z q b (fresh a.right)

private def pairTest (a : Room r g x y) (u : Space (outer r g x y) r) :
    Same (outer r g x y) r (Lift.ordered 7 x y) := by
  let Γ := outer r g x y
  have h : Seq Γ (args r g x y) := Seq.top.weak.weak
  have p : Seq Γ (mem 7 r) := Seq.top.weak
  let w := conj (unordered 9 x y 11) outside
  let b := conj (singleton 8 x 10) (ex 9 w)
  have d : Seq Γ (imp b (mem 8 r)) := by
    have t : Seq (b::Γ) b := Seq.top
    apply Seq.intro
    apply Seq.obtainEx t.second _ (fresh a.witness) (by simp [occurs,Ne.symm a.a])
    exact (u.down p).weak.weak.mp ((Seq.mp.liftTree first).mp Seq.top.second)
  have z : Same (mem 8 r::Γ) r (singleton 8 x 10) :=
    singletonTest u.weak Seq.top h.second.second.first.weak a.b (fresh a.one)
  exact Relativize.underEx z (twoSets a u.weak.weak) d (fresh a.left)

def graphEntry (a : Room r g x y) :
    Rule (args r g x y) (iff (edge g x y) (rel r (edge g x y))) := by
  let Γ := [args r g x y]
  have h : Seq Γ (args r g x y) := Seq.top
  have u := space h.first.first h.first.second a.h a.k a.m a.n
  have b : Seq Γ (imp (conj (mem 7 g) (Lift.ordered 7 x y)) (mem 7 r)) :=
    Seq.intro ((u.down h.second.first).weak.mp Seq.top.first)
  exact (Relativize.underEx (Relativize.member r 7 g) (pairTest a u.weak.weak) b
    (fresh a.atPair)).intro.proof

end LTF.UG3.Inward
