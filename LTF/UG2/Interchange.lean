import LTF.UG2.Readings
import LTF.UG2.IdProduct

/-! Reduction to a comparison on the square for a nonidentity left
argument. The comparison uses no table variable and quantifies no final
product. The identity branch is supplied by the actual row of I. -/
namespace LTF.UG2.Interchange
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D cell tests inSquare)
open Descent (I)
open Stage (mul triangle elt)
open Distribution (args)
open Relation (fresh)

set_option maxRecDepth 8192

def comparison := tests D (iff (query 41 46) (query 44 45))
def productsAt := conj (acts 41 42 44) (conj (acts 41 43 45) (acts 42 43 46))
def nonidentity := all 41 (all 42 (all 43 (imp args (imp (neg (eq 41 I))
  (all 44 (all 45 (all 46 (imp productsAt comparison))))))))

private def readAt : Rule (conj (acts 41 46 47) comparison) (acts 44 45 47) := by
  let p := conj (acts 41 46 47) comparison
  have h : Seq [p] p := Seq.top
  have d : Seq [p] (tests D (iff (cell 47) (query 44 45))) := by
    apply Seq.gen 15 _ (fresh (by decide +kernel))
    apply Seq.gen 16 _ (fresh (by decide +kernel))
    apply Seq.intro
    have w : Seq [inSquare D,p] (inSquare D) := Seq.top
    have a := h.first.second.spec.spec.weak.mp w
    have b := h.second.spec.spec.weak.mp w
    exact Seq.pair (Seq.intro (b.first.weak.mp (a.first.weak.mp Seq.top)))
      (Seq.intro (a.second.weak.mp (b.second.weak.mp Seq.top)))
  exact (Seq.pair h.first.first d).intro.proof

private def typed := all 100 (all 101 (imp (conj (elt 100) (elt 101))
  (all 102 (imp (mul 100 101 102) (elt 102)))))
private def core := conj nonidentity (conj law typed)
private def state := [neg (eq 41 I),mul 41 46 47,triangle,args,core]

private def actLaw (x y : Nat) := imp (conj (elt x) (elt y))
  (all 112 (iff (mul x y 112) (acts x y 112)))
private def typeLaw (x y : Nat) := imp (conj (elt x) (elt y))
  (all 102 (imp (mul x y 102) (elt 102)))

private def prod : Seq state productsAt := by
  have h : Seq state core := Seq.top.weak.weak.weak.weak
  have a : Seq state args := Seq.top.weak.weak.weak
  have b : Seq state triangle := Seq.top.weak.weak
  have l := h.second.first
  have x : Seq state (actLaw 41 42) := (l.inst 41 (by decide +kernel)).inst 42 (by decide +kernel)
  have y : Seq state (actLaw 41 43) := (l.inst 41 (by decide +kernel)).inst 43 (by decide +kernel)
  have z : Seq state (actLaw 42 43) := (l.inst 42 (by decide +kernel)).inst 43 (by decide +kernel)
  have u : Seq state (iff (mul 41 42 44) (acts 41 42 44)) :=
    (x.mp (Seq.pair a.first a.second.first)).inst 44 (by decide +kernel)
  have v : Seq state (iff (mul 41 43 45) (acts 41 43 45)) :=
    (y.mp (Seq.pair a.first a.second.second)).inst 45 (by decide +kernel)
  have w : Seq state (iff (mul 42 43 46) (acts 42 43 46)) :=
    (z.mp a.second).inst 46 (by decide +kernel)
  exact Seq.pair (u.first.mp b.first)
    (Seq.pair (v.first.mp b.second.first) (w.first.mp b.second.second))

private def outputs : Seq state (conj (elt 44) (conj (elt 45) (elt 46))) := by
  have h : Seq state core := Seq.top.weak.weak.weak.weak
  have a : Seq state args := Seq.top.weak.weak.weak
  have b : Seq state triangle := Seq.top.weak.weak
  have t := h.second.second
  have x : Seq state (typeLaw 41 42) := (t.inst 41 (by decide +kernel)).inst 42 (by decide +kernel)
  have y : Seq state (typeLaw 41 43) := (t.inst 41 (by decide +kernel)).inst 43 (by decide +kernel)
  have z : Seq state (typeLaw 42 43) := (t.inst 42 (by decide +kernel)).inst 43 (by decide +kernel)
  have u : Seq state (imp (mul 41 42 44) (elt 44)) :=
    (x.mp (Seq.pair a.first a.second.first)).inst 44 (by decide +kernel)
  have v : Seq state (imp (mul 41 43 45) (elt 45)) :=
    (y.mp (Seq.pair a.first a.second.second)).inst 45 (by decide +kernel)
  have w : Seq state (imp (mul 42 43 46) (elt 46)) :=
    (z.mp a.second).inst 46 (by decide +kernel)
  exact Seq.pair (u.mp b.first) (Seq.pair (v.mp b.second.first) (w.mp b.second.second))

private def resolve : Seq state (mul 44 45 47) := by
  have h : Seq state core := Seq.top.weak.weak.weak.weak
  have a : Seq state args := Seq.top.weak.weak.weak
  have t := outputs
  have l := h.second.first
  have x : Seq state (actLaw 41 46) := (l.inst 41 (by decide +kernel)).inst 46 (by decide +kernel)
  have y : Seq state (actLaw 44 45) := (l.inst 44 (by decide +kernel)).inst 45 (by decide +kernel)
  have u : Seq state (iff (mul 41 46 47) (acts 41 46 47)) :=
    (x.mp (Seq.pair a.first t.second.second)).inst 47 (by decide +kernel)
  have v : Seq state (iff (mul 44 45 47) (acts 44 45 47)) :=
    (y.mp (Seq.pair t.first t.second.first)).inst 47 (by decide +kernel)
  have k := (((h.first.spec.spec.spec.mp a).mp Seq.top).spec.spec.spec.mp prod)
  exact v.second.mp ((Seq.mp.liftTree readAt).mp (Seq.pair (u.first.mp Seq.top.weak) k))

private def branch : Rule core (Distribution.forProducts (imp (neg (eq 41 I))
    (mul 44 45 47))) := by
  have a := Seq.gen 47 resolve.intro.intro (fresh (by decide +kernel))
  have b := Seq.gen 46 a.intro (fresh (by decide +kernel))
  have c := Seq.gen 44 (Seq.gen 45 b (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have d := Seq.gen 43 c.intro (fresh (by decide +kernel))
  exact (Seq.gen 41 (Seq.gen 42 d (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

private def src := conj IdProduct.base (conj law nonidentity)
private def complete : Rule src Stage.ld := by
  let Γ := [mul 41 46 47,triangle,args,src]
  have h : Seq Γ src := Seq.top.weak.weak.weak
  have a : Seq Γ args := Seq.top.weak.weak
  have b : Seq Γ triangle := Seq.top.weak
  have t : Seq Γ typed := Alpha.convert
    ((Seq.mp.liftTree Distribution.outputs).mp h.first.first).second (by decide +kernel)
  have x := (Seq.mp.liftTree idProduct).mp h.first
  have y := (Seq.mp.liftTree branch).mp (Seq.pair h.second.second (Seq.pair h.second.first t))
  have u := ((x.spec.spec.spec.mp a).spec.spec.spec.mp b).spec.mp Seq.top
  have v := ((y.spec.spec.spec.mp a).spec.spec.spec.mp b).spec.mp Seq.top
  have n : Seq (neg (mul 44 45 47)::Γ) (neg (eq 41 I)) :=
    Seq.deny (u.weak.weak.mp Seq.top) Seq.top.weak
  have r : Seq Γ (mul 44 45 47) := Seq.raa (v.weak.mp n) Seq.top
  have k := Seq.gen 47 r.intro (fresh (by decide +kernel))
  have m := Seq.gen 46 k.intro (fresh (by decide +kernel))
  have z := Seq.gen 44 (Seq.gen 45 m (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have f := Seq.gen 43 z.intro (fresh (by decide +kernel))
  exact (Seq.gen 41 (Seq.gen 42 f (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def fromComparison (t : Rule ready Stage.total)
    (left : Rule ready (all 41 (imp (elt 41) (mul I 41 41))))
    (n : Rule ready nonidentity) : Rule ready Distribution.readings := by
  have h : Seq [ready] ready := Seq.top
  have s := (Seq.mp.liftTree t).mp h
  have u := (Seq.mp.liftTree left).mp h
  have w := (Seq.mp.liftTree n).mp h
  have d : Seq [ready] Stage.ld := (Seq.mp.liftTree complete).mp
    (Seq.pair (Seq.pair s u) (Seq.pair h.first.second w))
  exact Readings.ofLD t d.intro.proof

end LTF.UG2.Interchange
