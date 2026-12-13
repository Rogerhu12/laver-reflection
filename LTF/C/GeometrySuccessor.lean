import LTF.C.GuardedGeometry

/-! The actual successor height bound, from pairing and union. -/
namespace LTF.C.Hilbert.C2.Geometry
open Formula
open Descent (A)
open Restriction (unordered)

private theorem succFresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def unitSet := unordered 101 90 90 7
private def pairSet := unordered 102 90 101 7
private def sourceElt := conj (mem 3 102) (mem 7 3)
private def unionSet := all 7 (iff (mem 7 A) (ex 3 sourceElt))
private def succCtx := [unionSet,pairSet,unitSet]

private def intoSuccessor : Seq succCtx (imp (mem 7 A) (imp (neg (mem 7 90)) (eq 7 90))) := by
  let Γ := neg (mem 7 90) :: mem 7 A :: succCtx
  have u : Seq Γ unionSet := Seq.top.weak.weak
  have p : Seq Γ pairSet := Seq.top.weak.weak.weak
  have s : Seq Γ unitSet := Seq.top.weak.weak.weak.weak
  have r : Seq Γ (iff (mem 3 102) (imp (neg (eq 3 90)) (eq 3 101))) := p.inst 3 (by decide)
  have h : Seq Γ (eq 7 90) := by
    apply Seq.obtainEx (u.spec.first.mp Seq.top.weak) _ (succFresh (by decide)) (by decide)
    have b : Seq (sourceElt::Γ) sourceElt := Seq.top
    have n : Seq (sourceElt::Γ) (neg (eq 3 90)) :=
      Seq.deny (eqMove (Seq.top : Seq (eq 3 90::sourceElt::Γ) (eq 3 90)) b.second.weak (by decide)) Seq.top.weak.weak
    have k := (r.first.weak.mp b.first).mp n
    have v : Seq (sourceElt::Γ) (mem 7 101) := eqMove k b.second (by decide)
    have e := s.spec.first.weak.mp v
    exact Seq.raa (e.weak.mp Seq.top) Seq.top
  exact h.intro.intro

private def fromSuccessor : Seq succCtx (imp (imp (neg (mem 7 90)) (eq 7 90)) (mem 7 A)) := by
  let a := imp (neg (mem 7 90)) (eq 7 90)
  let Γ := all 3 (neg sourceElt) :: a :: succCtx
  have p : Seq Γ pairSet := Seq.top.weak.weak.weak
  have s : Seq Γ unitSet := Seq.top.weak.weak.weak.weak
  have k : Seq Γ a := Seq.top.weak
  have n : Seq Γ (all 3 (neg sourceElt)) := Seq.top
  have x : Seq Γ (iff (mem 90 102) (imp (neg (eq 90 90)) (eq 90 101))) := p.inst 90 (by decide)
  have y : Seq Γ (iff (mem 101 102) (imp (neg (eq 101 90)) (eq 101 101))) := p.inst 101 (by decide)
  have l := x.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 90)) Seq.top))
  have r := y.second.mp (Seq.intro (Seq.ax (.refl 101)))
  have z : Seq Γ (neg (mem 7 90)) :=
    Seq.deny (Seq.pair l.weak Seq.top) (n.inst 90 (by decide)).weak
  have m := s.spec.second.mp (Seq.intro (k.mp z).weak)
  have e : Seq (a::succCtx) (ex 3 sourceElt) := Seq.deny (Seq.pair r m) (n.inst 101 (by decide))
  have d : Seq (a::succCtx) unionSet := Seq.top.weak
  exact (d.spec.second.mp e).intro

def successorAt : Tree (ex A (succAt 90 A)) := by
  have a : Seq [] (ex 2 (unordered 2 90 90 3)) :=
    ((Seq.ax .pair).inst 90 (by decide)).inst 90 (by decide)
  have b : Seq [unitSet] (ex 2 (unordered 2 90 101 3)) :=
    ((Seq.ax .pair).inst 90 (by decide)).inst 101 (by decide)
  have c : Seq [pairSet,unitSet] (ex 1 (all 2 (iff (mem 2 1)
      (ex 3 (conj (mem 3 102) (mem 2 3)))))) := (Seq.ax .union).inst 102 (by decide)
  have s : Seq [] (ex 101 unitSet) := Alpha.convert a (by decide)
  have p : Seq [unitSet] (ex 102 pairSet) := Alpha.convert b (by decide)
  have u : Seq [pairSet,unitSet] (ex A unionSet) := Alpha.convert c (by decide)
  have z : Seq succCtx (succAt 90 A) :=
    Seq.gen 7 (Seq.pair intoSuccessor fromSuccessor) (succFresh (by decide))
  have d : Seq [] (ex A (succAt 90 A)) := by
    apply Seq.obtainEx s _ (succFresh (by decide)) (by decide)
    apply Seq.obtainEx p _ (succFresh (by decide)) (by decide)
    apply Seq.obtainEx u _ (succFresh (by decide)) (by decide)
    exact Seq.witness A z
  exact d.proof

#check successorAt
#print axioms successorAt
end LTF.C.Hilbert.C2.Geometry
