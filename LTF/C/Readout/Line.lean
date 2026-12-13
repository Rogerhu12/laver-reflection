import LTF.C.Readout.Closure
import LTF.C.Readout.Kernel

/-! Local facts for halving the first return in pure ZF.

Let c be a nonunit orbit value killed by every nonunit orbit row. Its
kernel on the orbit is exactly the intersection of these kernels. As long
as p = c*v is nonunit, the next value c*(v*g) is p*g. Both facts apply
to the original multiplication graph without choosing a table of indices.
-/
namespace LTF.C.Hilbert.Readout.Line
open Formula
open Descent (I)
open Stage (g elt mul)
open OrbitClosure (hit)
open Kernel (kills)

def point (z : Nat) := conj (hit z) (conj (elt z) (neg (eq z I)))
def common (z : Nat) := all 60 (imp (hit 60) (imp (neg (eq 60 I)) (kills 60 z)))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def intersection := all 65 (imp (point 65) (imp (common 65)
  (all 66 (imp (hit 66) (iff (kills 65 66) (common 66))))))

private def coreCtx := [hit 66,common 65,point 65,Reduction.data]
private def testCtx := neg (eq 60 I)::hit 60::kills 65 66::coreCtx

private def propagate : Seq testCtx (kills 60 66) := by
  have h : Seq testCtx Reduction.data := Seq.top.weak.weak.weak.weak.weak.weak
  have c : Seq testCtx (point 65) := Seq.top.weak.weak.weak.weak.weak
  have t : Seq testCtx (common 65) := Seq.top.weak.weak.weak.weak
  have k : Seq testCtx (kills 65 66) := Seq.top.weak.weak
  have b := (Seq.mp.liftTree OrbitClosure.range).mp h
  have u : Seq testCtx (imp (hit 60) (elt 60)) := b.inst 60 (by decide)
  have v : Seq testCtx (imp (hit 66) (elt 66)) := b.inst 66 (by decide)
  have x := u.mp (Seq.top.weak : Seq testCtx (hit 60))
  have y := v.mp (Seq.top.weak.weak.weak : Seq testCtx (hit 66))
  have a := (Seq.mp.liftTree Kernel.action).mp h.second.first
  have d : Seq testCtx (Kernel.acts 60 65 66 I) :=
    (((a.inst 60 (by decide)).inst 65 (by decide)).inst 66 (by decide)).inst I (by decide)
  have f := (d.mp (Seq.pair x (Seq.pair c.second.first y))).mp k
  have e : Seq testCtx (imp (elt 60) (conj (mul I 60 60) (kills 60 I))) :=
    h.second.first.second.second.first.inst 60 (by decide)
  exact (f.second.mp ((t.spec.mp Seq.top.weak).mp Seq.top)).mp (e.mp x).second

private def agree : Seq coreCtx (iff (kills 65 66) (common 66)) := by
  have a : Seq coreCtx (point 65) := Seq.top.weak.weak
  apply Seq.pair
  · apply Seq.intro
    apply Seq.gen 60 _ (fresh (by decide))
    exact propagate.intro.intro
  · apply Seq.intro
    have b : Seq (common 66::coreCtx) (common 66) := Seq.top
    have t : Seq (common 66::coreCtx) (imp (hit 65) (imp (neg (eq 65 I)) (kills 65 66))) :=
      b.inst 65 (by decide)
    exact (t.mp a.first.weak).mp a.second.second.weak

def kernel : Tree (imp Reduction.data intersection) := by
  have d : Seq [Reduction.data] intersection := by
    apply Seq.gen 65 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    apply Seq.gen 66 _ (fresh (by decide))
    exact agree.intro
  exact d.intro.proof

private def inputs := conj (elt 68) (conj (elt 65) (elt g))
private def products := conj (kills 68 65) (conj (mul 65 g 48) (mul 68 48 69))
private def cell := conj (elt 43) (conj (mul 68 g 43)
  (all 44 (imp (mul 68 g 44) (eq 43 44))))
private def skipCtx := [cell,products,inputs,Reduction.core]

/-- Given p*c = I, the value p*(c*g) is the same as p*g. -/
private def distribute : Seq skipCtx (mul I 43 69) := by
  have d : Seq skipCtx Reduction.core := Seq.top.weak.weak.weak
  have a : Seq skipCtx inputs := Seq.top.weak.weak
  have t : Seq skipCtx products := Seq.top.weak
  have p : Seq skipCtx cell := Seq.top
  have ld : Seq skipCtx (imp inputs
      (all 44 (all 45 (all 46 (imp (conj (mul 68 65 44)
        (conj (mul 68 g 45) (mul 65 g 46)))
        (all 47 (imp (mul 68 46 47) (mul 44 45 47)))))))) :=
    ((d.second.second.second.inst 68 (by decide)).inst 65 (by decide)).inst g (by decide)
  have r : Seq skipCtx (imp (conj (kills 68 65) (conj (mul 68 g 43) (mul 65 g 48)))
      (all 47 (imp (mul 68 48 47) (mul I 43 47)))) :=
    (((ld.mp a).inst I (by decide)).inst 43 (by decide)).inst 48 (by decide)
  have b : Seq skipCtx (imp (mul 68 48 69) (mul I 43 69)) :=
    (r.mp (Seq.pair t.first (Seq.pair p.second.first t.second.first))).inst 69 (by decide)
  exact b.mp t.second.second

private def skip : Tree (imp Reduction.core (imp inputs (imp products (mul 68 g 69)))) := by
  let Γ := [products,inputs,Reduction.core]
  have d : Seq Γ Reduction.core := Seq.top.weak.weak
  have a : Seq Γ inputs := Seq.top.weak
  have k : Seq Γ (imp (conj (elt 68) (elt g)) (ex 43 cell)) :=
    (d.second.first.inst 68 (by decide)).inst g (by decide)
  have r : Seq skipCtx (mul 68 g 69) := by
    have c : Seq skipCtx cell := Seq.top
    have u : Seq skipCtx (imp (elt 43) (conj (mul I 43 43) (kills 43 I))) :=
      d.second.second.first.weak.inst 43 (by decide)
    have f := (Seq.mp.liftTree Kernel.functional).mp d.second.first
    have s : Seq Γ (imp (conj (elt I) (elt 43)) (all 45 (all 46
        (imp (mul I 43 45) (imp (mul I 43 46) (eq 45 46)))))) :=
      (f.inst I (by decide)).inst 43 (by decide)
    have e : Seq skipCtx (imp (mul I 43 43) (imp (mul I 43 69) (eq 43 69))) :=
      ((s.weak.mp (Seq.pair d.first.first.weak c.first)).inst 43 (by decide)).inst 69 (by decide)
    exact eqMove ((e.mp (u.mp c.first).first).mp distribute) c.second.first (by decide)
  have t := Seq.obtainEx (k.mp (Seq.pair a.first a.second.second)) r
    (fresh (by decide)) (by decide)
  exact t.intro.intro.intro.proof

def cellStep (c v w p q : Nat) :=
  conj (hit v) (conj (mul v g w) (conj (mul c v p)
    (conj (neg (eq p I)) (mul c w q))))
def shift := all 65 (imp (point 65) (imp (common 65)
  (all 66 (all 67 (all 68 (all 69
    (imp (cellStep 65 66 67 68 69) (mul 68 g 69))))))))

private def ctx := [cellStep 65 66 67 68 69,common 65,point 65,Reduction.data]
private def product := mul 65 g 48

private def transport : Seq (product::ctx) (mul 68 48 69) := by
  let Γ := product::ctx
  have d : Seq Γ Reduction.data := Seq.top.weak.weak.weak.weak
  have c : Seq Γ (point 65) := Seq.top.weak.weak.weak
  have w : Seq Γ (cellStep 65 66 67 68 69) := Seq.top.weak
  have t : Seq Γ (imp (hit 66) (elt 66)) :=
    ((Seq.mp.liftTree OrbitClosure.range).mp d).inst 66 (by decide)
  have ld : Seq Γ (imp (conj (elt 65) (conj (elt 66) (elt g)))
      (all 44 (all 45 (all 46 (imp (conj (mul 65 66 44)
        (conj (mul 65 g 45) (mul 66 g 46)))
        (all 47 (imp (mul 65 46 47) (mul 44 45 47)))))))) :=
    ((d.second.first.second.second.second.inst 65 (by decide)).inst 66 (by decide)).inst g
      (by decide)
  have s := ld.mp (Seq.pair c.second.first (Seq.pair (t.mp w.first) d.second.first.first.second))
  have r : Seq Γ (imp (conj (mul 65 66 68) (conj product (mul 66 g 67)))
      (all 47 (imp (mul 65 67 47) (mul 68 48 47)))) :=
    ((s.inst 68 (by decide)).inst 48 (by decide)).inst 67 (by decide)
  have b : Seq Γ (imp (mul 65 67 69) (mul 68 48 69)) :=
    (r.mp (Seq.pair w.second.second.first (Seq.pair Seq.top w.second.first))).inst 69 (by decide)
  exact b.mp w.second.second.second.second

private def next : Seq ctx (mul 68 g 69) := by
  have d : Seq ctx Reduction.data := Seq.top.weak.weak.weak
  have c : Seq ctx (point 65) := Seq.top.weak.weak
  have a : Seq ctx (common 65) := Seq.top.weak
  have w : Seq ctx (cellStep 65 66 67 68 69) := Seq.top
  have b := d.second.first
  have f := (Seq.mp.liftTree OrbitClosure.derive).mp d
  have z : Seq ctx (imp (hit 65) (imp (hit 66) (imp (mul 65 66 68) (hit 68)))) :=
    ((f.inst 65 (by decide)).inst 66 (by decide)).inst 68 (by decide)
  have p := ((z.mp c.first).mp w.first).mp w.second.second.first
  have e : Seq ctx (imp (hit 68) (elt 68)) :=
    ((Seq.mp.liftTree OrbitClosure.range).mp d).inst 68 (by decide)
  have k : Seq ctx (imp (hit 68) (imp (neg (eq 68 I)) (kills 68 65))) :=
    a.inst 68 (by decide)
  have y := (k.mp p).mp w.second.second.second.first
  have x : Seq ctx (imp (conj (elt 65) (elt g)) (ex 48 product)) :=
    (((Seq.mp.liftTree Distribution.outputs).mp b.second.first).first.inst 65
      (by decide)).inst g (by decide)
  have pair := Seq.pair c.second.first b.first.second
  have r := ((Seq.mp.liftTree skip).mp b).mp (Seq.pair (e.mp p) pair)
  exact Seq.obtainEx (x.mp pair) (r.weak.mp (Seq.pair y.weak (Seq.pair Seq.top transport)))
    (fresh (by decide)) (by decide)

def step : Tree (imp Reduction.data shift) := by
  have s : Seq [Reduction.data] shift := by
    apply Seq.gen 65 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    apply Seq.gen 66 _ (fresh (by decide))
    apply Seq.gen 67 _ (fresh (by decide))
    apply Seq.gen 68 _ (fresh (by decide))
    apply Seq.gen 69 _ (fresh (by decide))
    exact next.intro
  exact s.intro.proof

end LTF.C.Hilbert.Readout.Line
