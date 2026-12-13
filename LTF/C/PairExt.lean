import LTF.C.Height

/-!
# Extensionality of clean relations

An edge test gives an existentially quantified pair object. Recovering
the original member of the graph therefore needs uniqueness of that
object for the two fixed coordinates. We prove uniqueness directly by
applying extensionality to the three unordered sets in a pair.
-/
namespace LTF.C.Hilbert.PairExt
open Formula
open Height (pairAt inSquare D clean cell tests)
open Restriction (unordered)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula} {p q : Formula}

private def rename {i j : Nat} (d : Seq Γ (ex i p))
    (f : Fresh i Γ) (side : q.occurs i = false)
    (ok : q.allowed j i = true) (e : q.change j i = p) : Seq Γ (ex j q) := by
  have a : Seq (all j (neg q)::Γ) (all j (neg q)) := Seq.top
  have h : Seq (all j (neg q)::Γ) (neg (q.change j i)) := a.inst i ok
  rw [e] at h
  exact Seq.deny (Seq.gen i h (f.cons (by simp [occurs,side]))) d.weak

private def same {x y : Nat} (e : Seq Γ (imp (all 2 (iff (mem 2 x) (mem 2 y))) (eq x y)))
    (f : Fresh 2 Γ) (l : Seq Γ (iff (mem 2 x) p)) (r : Seq Γ (iff (mem 2 y) p)) :
    Seq Γ (eq x y) :=
  e.mp (Seq.gen 2 (Seq.pair
    (Seq.intro (r.second.weak.mp (l.first.weak.mp Seq.top)))
    (Seq.intro (l.second.weak.mp (r.first.weak.mp Seq.top)))) f)

private def inner (t u v : Nat) :=
  conj (unordered v 15 16 11) (unordered t u v 12)
private def outer (t u : Nat) := conj (singleton u 15 10) (ex 9 (inner t u 9))

private def ctx := [inner 13 40 41, inner 7 8 9, outer 7 8, outer 13 40, pairAt 13, pairAt 7]

private def matchSingleton : Seq ctx (eq 8 40) := by
  have a : Seq ctx (outer 7 8) := Seq.top.weak.weak
  have b : Seq ctx (outer 13 40) := Seq.top.weak.weak.weak
  have e : Seq ctx (imp (all 2 (iff (mem 2 8) (mem 2 40))) (eq 8 40)) :=
    ((Seq.ax .ext).inst 8 (by decide)).inst 40 (by decide)
  exact same (p:=eq 2 15) e (fresh (by decide))
    (a.first.inst 2 (by decide)) (b.first.inst 2 (by decide))

private def matchUnordered : Seq ctx (eq 9 41) := by
  have a : Seq ctx (inner 7 8 9) := Seq.top.weak
  have b : Seq ctx (inner 13 40 41) := Seq.top
  have e : Seq ctx (imp (all 2 (iff (mem 2 9) (mem 2 41))) (eq 9 41)) :=
    ((Seq.ax .ext).inst 9 (by decide)).inst 41 (by decide)
  exact same (p:=imp (neg (eq 2 15)) (eq 2 16)) e (fresh (by decide))
    (a.first.inst 2 (by decide)) (b.first.inst 2 (by decide))

/-- Substitute the two auxiliary set equalities through the outer pair
description, then use extensionality once more. -/
private def matchOuter : Seq ctx (eq 7 13) := by
  have a : Seq ctx (inner 7 8 9) := Seq.top.weak
  have b : Seq ctx (inner 13 40 41) := Seq.top
  have u : Seq ctx (unordered 7 40 9 12) :=
    ((Seq.ax (.eqChange 8 40 (unordered 7 8 9 12) (by decide))).mp matchSingleton).mp a.second
  have v : Seq ctx (unordered 7 40 41 12) :=
    ((Seq.ax (.eqChange 9 41 (unordered 7 40 9 12) (by decide))).mp matchUnordered).mp u
  have e : Seq ctx (imp (all 2 (iff (mem 2 7) (mem 2 13))) (eq 7 13)) :=
    ((Seq.ax .ext).inst 7 (by decide)).inst 13 (by decide)
  exact same (p:=imp (neg (eq 2 40)) (eq 2 41)) e (fresh (by decide))
    (v.inst 2 (by decide)) (b.second.inst 2 (by decide))

/-- Uniqueness for fixed coordinates in slots 15 and 16. The two
candidate Kuratowski pair objects occupy slots 7 and 13. -/
def unique : Tree (imp (pairAt 7) (imp (pairAt 13) (eq 7 13))) := by
  let Δ := [pairAt 13,pairAt 7]
  have z : Seq Δ (ex 40 (outer 13 40)) :=
    rename (Seq.top : Seq Δ (pairAt 13)) (fresh (by decide)) (by decide) (by decide) rfl
  have y : Seq (outer 13 40::Δ) (ex 41 (inner 13 40 41)) := by
    have t : Seq (outer 13 40::Δ) (outer 13 40) := Seq.top
    exact rename t.second (fresh (by decide)) (by decide) (by decide) rfl
  have d : Seq Δ (eq 7 13) := by
    apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
    have r : Seq (outer 13 40::Δ) (pairAt 7) := Seq.top.weak.weak
    apply Seq.obtainEx r _ (fresh (by decide)) (by decide)
    have t : Seq (outer 7 8::outer 13 40::Δ) (outer 7 8) := Seq.top
    apply Seq.obtainEx t.second _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx y.weak.weak matchOuter (fresh (by decide)) (by decide)
  exact d.intro.intro.proof

private def side (b : Bool) := if b then 47 else 48

/-- With a concrete pair object in hand, the existential edge test can
be replaced by a single membership assertion. -/
private def recover (b : Bool) :
    Tree (imp (pairAt 13) (iff (mem 13 (side b)) (cell (side b)))) := by
  let g := side b
  have r : Seq [pairAt 13] (iff (mem 13 g) (cell g)) := by
    apply Seq.pair
    · apply Seq.intro
      have d : Seq [mem 13 g,pairAt 13] (conj (mem 13 g) (pairAt 13)) :=
        Seq.pair Seq.top Seq.top.weak
      apply Seq.deny d.weak
      let n := all 7 (neg (conj (mem 7 g) (pairAt 7)))
      have h : Seq [n,mem 13 g,pairAt 13] n := Seq.top
      have a : (neg (conj (mem 7 g) (pairAt 7))).allowed 7 13 = true := by
        unfold g; cases b <;> decide
      have e : (neg (conj (mem 7 g) (pairAt 7))).change 7 13 =
          neg (conj (mem 13 g) (pairAt 13)) := by unfold g; cases b <;> rfl
      exact e ▸ h.inst 13 a
    · apply Seq.intro
      have h : Seq [cell g,pairAt 13] (cell g) := Seq.top
      apply Seq.obtainEx h _ (fresh (by unfold g; cases b <;> decide))
        (by unfold g; cases b <;> decide)
      let Δ := [conj (mem 7 g) (pairAt 7),cell g,pairAt 13]
      have k : Seq Δ (conj (mem 7 g) (pairAt 7)) := Seq.top
      have u := ((Seq.mp.liftTree unique).mp k.second).mp Seq.top.weak.weak
      have v := ((Seq.ax (.eqChange 7 13 (mem 7 g) rfl)).mp u).mp k.first
      have e : (mem 7 g).change 7 13 = mem 13 g := by unfold g; cases b <;> rfl
      exact e ▸ v
  exact r.intro.proof

private def agrees := tests D (iff (cell 47) (cell 48))
private def sides := [agrees,clean 48,clean 47]
private def visible := conj (inSquare D) (pairAt 13)

private def incidence {Δ : List Formula} (a : Seq Δ agrees) (v : Seq Δ visible) :
    Seq Δ (iff (mem 13 47) (mem 13 48)) := by
  have l := (Seq.mp.liftTree (recover true)).mp v.second
  have r := (Seq.mp.liftTree (recover false)).mp v.second
  have s := a.spec.spec.mp v.first
  exact Seq.pair
    (Seq.intro (r.second.weak.mp (s.first.weak.mp (l.first.weak.mp Seq.top))))
    (Seq.intro (l.second.weak.mp (s.second.weak.mp (r.first.weak.mp Seq.top))))

private def includeSide (b : Bool) : Seq sides (imp (mem 13 (side b)) (mem 13 (side (!b)))) := by
  cases b with
  | true =>
    have c : Seq sides (clean 47) := Seq.top.weak.weak
    have h : Seq sides (imp (mem 13 47) (Height.keep 13)) := c.inst 13 (by decide)
    apply Seq.intro
    have d := h.weak.mp Seq.top
    apply Seq.obtainEx d _ (fresh (by decide)) (by decide)
    have w : Seq (ex 16 visible::mem 13 47::sides) (ex 16 visible) := Seq.top
    apply Seq.obtainEx w _ (fresh (by decide)) (by decide)
    exact (incidence Seq.top.weak.weak.weak Seq.top).first.mp Seq.top.weak.weak
  | false =>
    have c : Seq sides (clean 48) := Seq.top.weak
    have h : Seq sides (imp (mem 13 48) (Height.keep 13)) := c.inst 13 (by decide)
    apply Seq.intro
    have d := h.weak.mp Seq.top
    apply Seq.obtainEx d _ (fresh (by decide)) (by decide)
    have w : Seq (ex 16 visible::mem 13 48::sides) (ex 16 visible) := Seq.top
    apply Seq.obtainEx w _ (fresh (by decide)) (by decide)
    exact (incidence Seq.top.weak.weak.weak Seq.top).second.mp Seq.top.weak.weak

/-- Clean relations are equal when their cells agree on the square. -/
def compare : Tree (imp (clean 47) (imp (clean 48) (imp
    (tests D (iff (Descent.edge 47 15 16) (Descent.edge 48 15 16))) (eq 47 48)))) := by
  have both : Seq sides (all 13 (iff (mem 13 47) (mem 13 48))) :=
    Seq.gen 13 (Seq.pair (includeSide true) (includeSide false)) (fresh (by decide))
  have atTwo : Seq sides (iff (mem 2 47) (mem 2 48)) := both.inst 2 (by decide)
  have e : Seq sides (imp (all 2 (iff (mem 2 47) (mem 2 48))) (eq 47 48)) :=
    ((Seq.ax .ext).inst 47 (by decide)).inst 48 (by decide)
  exact (e.mp (Seq.gen 2 atTwo (fresh (by decide)))).intro.intro.intro.proof

end LTF.C.Hilbert.PairExt
