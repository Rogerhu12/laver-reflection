import LTF.C.Readout.Coordinates
import LTF.C.Readout.Kernel

/-!
# The multiplication graph on the first-return interval

Slot 1 holds r. A cell is guarded at all three coordinates by membership
in the inclusive interval [0,r]. Its multiplication test uses the actual
multiplication graph on the underlying orbit representatives.
-/
namespace LTF.C.Hilbert.Readout.Table
open Formula
open Stage (elt mul)
open OrbitCover (le)
open OrbitClosure (hit)
open Coordinates (label)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def inRange (i : Nat) := le i 1
def inputs (i j : Nat) := conj (inRange i) (inRange j)
def triple (i j k x y z : Nat) := conj (label i x) (conj (label j y) (label k z))
def action (i j k : Nat) := all 81 (all 82 (all 83
  (imp (triple i j k 81 82 83) (mul 81 82 83))))
def cell (i j k : Nat) := conj (inputs i j) (conj (inRange k) (action i j k))
def total := all 70 (all 71 (imp (inputs 70 71) (ex 72 (conj (inRange 72) (cell 70 71 72)))))
def single := all 70 (all 71 (all 72 (all 73 (imp (cell 70 71 72)
  (imp (cell 70 71 73) (eq 72 73))))))
def laws := conj total single

def visible := all 70 (all 60 (imp (label 70 60) (conj (hit 60) (elt 60))))
private def visCtx := [label 70 60,Reduction.positive]
private def found : Seq visCtx (hit 60) := by
  have a : Seq visCtx (label 70 60) := Seq.top
  have h : Seq visCtx Reduction.positive := Seq.top.weak
  let Γ := neg (hit 60)::visCtx
  have n : Seq Γ (neg (Coordinates.atZero 70 60)) := by
    let Δ := Coordinates.atZero 70 60::Γ
    have e : Seq Δ (Coordinates.atZero 70 60) := Seq.top
    have u : Seq Δ (neg (hit Descent.I)) :=
      eqMove e.second (Seq.top.weak : Seq Δ (neg (hit 60))) (by decide)
    apply Seq.deny _ u
    apply Seq.deny h.second.first.weak.weak.weak
    let t := all 13 (neg (Descent.edge Orbit.Q 13 Descent.I))
    exact (Seq.top : Seq (t::Δ) t).inst 1 (by decide)
  have f : Seq Γ (hit 60) := by
    apply Seq.obtainEx (a.weak.mp n) _ (fresh (by decide)) (by decide)
    let Δ := Coordinates.entry 16 70 60::Γ
    have e : Seq Δ (Coordinates.entry 16 70 60) := Seq.top
    apply Seq.deny e.second.second.weak
    let t := all 13 (neg (Descent.edge Orbit.Q 13 60))
    exact (Seq.top : Seq (t::Δ) t).inst 16 (by decide)
  exact Seq.raa f Seq.top

def range : Tree (imp Reduction.data (imp Reduction.positive visible)) := by
  let Γ := [label 70 60,Reduction.positive,Reduction.data]
  have h : Seq Γ Reduction.data := Seq.top.weak.weak
  have f := ((Seq.mp.liftTree found.intro.intro.proof).mp
    (Seq.top.weak : Seq Γ Reduction.positive)).mp (Seq.top : Seq Γ (label 70 60))
  have u : Seq Γ (imp (hit 60) (elt 60)) :=
    ((Seq.mp.liftTree OrbitClosure.range).mp h).inst 60 (by decide)
  have v := Seq.gen 60 (Seq.pair f (u.mp f)).intro (fresh (by decide))
  exact (Seq.gen 70 v (fresh (by decide))).intro.intro.proof

def realization := all 70 (all 71 (all 72 (all 60 (all 67 (all 62
  (imp (triple 70 71 72 60 67 62) (imp (mul 60 67 62) (action 70 71 72))))))))
private def realCtx := [triple 70 71 72 81 82 83,mul 60 67 62,triple 70 71 72 60 67 62,
  Coordinates.single]

private def transport : Seq realCtx (mul 81 82 83) := by
  have h : Seq realCtx Coordinates.single := Seq.top.weak.weak.weak
  have a : Seq realCtx (triple 70 71 72 60 67 62) := Seq.top.weak.weak
  have b : Seq realCtx (triple 70 71 72 81 82 83) := Seq.top
  have m : Seq realCtx (mul 60 67 62) := Seq.top.weak
  have x : Seq realCtx (imp (label 70 60) (imp (label 70 81) (eq 60 81))) :=
    ((h.inst 70 (by decide)).spec).inst 81 (by decide)
  have y : Seq realCtx (imp (label 71 67) (imp (label 71 82) (eq 67 82))) :=
    ((h.inst 71 (by decide)).inst 67 (by decide)).inst 82 (by decide)
  have z : Seq realCtx (imp (label 72 62) (imp (label 72 83) (eq 62 83))) :=
    ((h.inst 72 (by decide)).inst 62 (by decide)).inst 83 (by decide)
  have p : Seq realCtx (mul 81 67 62) := eqMove ((x.mp a.first).mp b.first) m (by decide)
  have q : Seq realCtx (mul 81 82 62) :=
    eqMove ((y.mp a.second.first).mp b.second.first) p (by decide)
  exact eqMove ((z.mp a.second.second).mp b.second.second) q (by decide)

def realize : Tree (imp Coordinates.single realization) := by
  have d : Seq [Coordinates.single] realization := by
    apply Seq.gen 70 _ (fresh (by decide))
    apply Seq.gen 71 _ (fresh (by decide))
    apply Seq.gen 72 _ (fresh (by decide))
    apply Seq.gen 60 _ (fresh (by decide))
    apply Seq.gen 67 _ (fresh (by decide))
    apply Seq.gen 62 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    apply Seq.gen 81 _ (fresh (by decide))
    apply Seq.gen 82 _ (fresh (by decide))
    apply Seq.gen 83 _ (fresh (by decide))
    exact transport.intro
  exact d.intro.proof

private def pair (x y : Nat) := conj (label 70 x) (label 71 y)
private def both := ex 60 (ex 67 (pair 60 67))

private def choosePair : Tree (imp Coordinates.total (imp (inputs 70 71) both)) := by
  let Γ := [inputs 70 71,Coordinates.total]
  have t : Seq Γ Coordinates.total := Seq.top.weak
  have a : Seq Γ (inputs 70 71) := Seq.top
  have u : Seq Γ (imp (inRange 70) (ex 60 (label 70 60))) := t.inst 70 (by decide)
  have v : Seq Γ (imp (inRange 71) (ex 60 (label 71 60))) := t.inst 71 (by decide)
  have r : Seq Γ (ex 67 (label 71 67)) := by
    apply Seq.deny _ (v.mp a.second).weak
    let k := all 67 (neg (label 71 67))
    have n : Seq (k::Γ) k := Seq.top
    exact Seq.gen 60 (n.inst 60 (by decide)) (fresh (by decide))
  have p : Seq Γ both := by
    apply Seq.obtainEx (u.mp a.first) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx r.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness 60 (Seq.witness 67 (Seq.pair Seq.top.weak Seq.top))
  exact p.intro.intro.proof

def given := conj Coordinates.laws (conj visible
  (conj OrbitClosure.closed (conj Distribution.inhabited Kernel.det)))

def prepare : Tree (imp Reduction.data (imp Reduction.positive given)) := by
  let Γ := [Reduction.positive,Reduction.data]
  have d : Seq Γ Reduction.data := Seq.top.weak
  have l := ((Seq.mp.liftTree Coordinates.derive).mp d).mp (Seq.top : Seq Γ Reduction.positive)
  have v := ((Seq.mp.liftTree range).mp d).mp (Seq.top : Seq Γ Reduction.positive)
  have u := (Seq.mp.liftTree OrbitClosure.derive).mp d
  have n := d.second.first.second.first
  have f := ((Seq.mp.liftTree Distribution.outputs).mp n).first
  have g := (Seq.mp.liftTree Kernel.functional).mp n
  exact (Seq.pair l (Seq.pair v (Seq.pair u (Seq.pair f g)))).intro.intro.proof

private def wherePair := conj (conj (hit 60) (elt 60)) (conj (hit 67) (elt 67))
private def readPair : Tree (imp visible (imp (pair 60 67) wherePair)) := by
  let Γ := [pair 60 67,visible]
  have h : Seq Γ visible := Seq.top.weak
  have p : Seq Γ (pair 60 67) := Seq.top
  have b : Seq Γ (imp (label 71 67) (conj (hit 67) (elt 67))) :=
    (h.inst 71 (by decide)).inst 67 (by decide)
  exact (Seq.pair (h.spec.spec.mp p.first) (b.mp p.second)).intro.intro.proof

private def product := mul 60 67 48
private def totalCtx := [product,pair 60 67,inputs 70 71,given]
private def existsOutput := ex 72 (conj (inRange 72) (cell 70 71 72))

private def output : Seq totalCtx existsOutput := by
  have t : Seq totalCtx given := Seq.top.weak.weak.weak
  have a : Seq totalCtx (pair 60 67) := Seq.top.weak
  have m : Seq totalCtx product := Seq.top
  have g := ((Seq.mp.liftTree readPair).mp t.second.first).mp a
  have h : Seq totalCtx (imp (hit 60) (imp (hit 67) (imp product (hit 48)))) :=
    ((t.second.second.first.inst 60 (by decide)).inst 67 (by decide)).inst 48 (by decide)
  have u : Seq totalCtx (imp (hit 48) (ex 63 (conj (inRange 63) (label 63 48)))) :=
    t.first.second.first.inst 48 (by decide)
  have r := (Seq.mp.liftTree realize).mp t.first.second.second.first
  have w : Seq totalCtx (imp (triple 70 71 63 60 67 48)
      (imp product (action 70 71 63))) :=
    ((r.spec.spec.inst 63 (by decide)).spec.spec).inst 48 (by decide)
  apply Seq.obtainEx (u.mp (((h.mp g.first.first).mp g.second.first).mp m)) _
    (fresh (by decide)) (by decide)
  let Γ := conj (inRange 63) (label 63 48)::totalCtx
  have z : Seq Γ (conj (inRange 63) (label 63 48)) := Seq.top
  have l : Seq Γ (triple 70 71 63 60 67 48) := Seq.pair a.first.weak (Seq.pair a.second.weak z.second)
  have c : Seq Γ (cell 70 71 63) :=
    Seq.pair Seq.top.weak.weak.weak (Seq.pair z.first ((w.weak.mp l).mp m.weak))
  apply Seq.deny (Seq.pair z.first c).weak
  let q := all 72 (neg (conj (inRange 72) (cell 70 71 72)))
  exact (Seq.top : Seq (q::Γ) q).inst 63 (by decide)

private def makeProduct : Tree (imp given (imp (inputs 70 71)
    (imp (pair 60 67) existsOutput))) := by
  let Γ := [pair 60 67,inputs 70 71,given]
  have h : Seq Γ given := Seq.top.weak.weak
  have u := ((Seq.mp.liftTree readPair).mp h.second.first).mp (Seq.top : Seq Γ (pair 60 67))
  have t : Seq Γ (imp (conj (elt 60) (elt 67)) (ex 48 product)) :=
    (h.second.second.second.first.inst 60 (by decide)).inst 67 (by decide)
  have p := t.mp (Seq.pair u.first.second u.second.second)
  exact (Seq.obtainEx p output (fresh (by decide)) (by decide)).intro.intro.intro.proof

private def existence : Tree (imp given total) := by
  let Γ := [inputs 70 71,given]
  have h : Seq Γ given := Seq.top.weak
  have a := ((Seq.mp.liftTree choosePair).mp h.first.first).mp (Seq.top : Seq Γ (inputs 70 71))
  have f := ((Seq.mp.liftTree makeProduct).mp h).mp (Seq.top : Seq Γ (inputs 70 71))
  have r : Seq Γ existsOutput := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx Seq.top (f.weak.weak.mp Seq.top) (fresh (by decide)) (by decide)
  have t := Seq.gen 71 r.intro (fresh (by decide))
  exact (Seq.gen 70 t (fresh (by decide))).intro.proof

private def readCtx := [cell 70 71 72,product,pair 60 67,given]

private def readOutput : Seq readCtx (label 72 48) := by
  have h : Seq readCtx given := Seq.top.weak.weak.weak
  have a : Seq readCtx (pair 60 67) := Seq.top.weak.weak
  have c : Seq readCtx (cell 70 71 72) := Seq.top
  have y : Seq readCtx (ex 62 (label 72 62)) := by
    have k : Seq [Coordinates.total,inRange 72] (imp (inRange 72) (ex 60 (label 72 60))) :=
      (Seq.top : Seq [Coordinates.total,inRange 72] Coordinates.total).inst 72 (by decide)
    have d : Seq [Coordinates.total,inRange 72] (ex 62 (label 72 62)) := by
      apply Seq.deny _ (k.mp Seq.top.weak).weak
      let b := all 62 (neg (label 72 62))
      have u : Seq [b,Coordinates.total,inRange 72] b := Seq.top
      exact Seq.gen 60 (u.inst 60 (by decide)) (fresh (by decide))
    exact ((Seq.mp.liftTree d.intro.intro.proof).mp c.second.first).mp h.first.first
  have e := ((Seq.mp.liftTree readPair).mp h.second.first).mp a
  have v : Seq readCtx (imp (conj (elt 60) (elt 67)) (all 45 (all 46
      (imp (mul 60 67 45) (imp (mul 60 67 46) (eq 45 46)))))) :=
    (h.second.second.second.second.inst 60 (by decide)).inst 67 (by decide)
  have f : Seq readCtx (imp (mul 60 67 62) (imp product (eq 62 48))) :=
    ((v.mp (Seq.pair e.first.second e.second.second)).inst 62 (by decide)).inst 48 (by decide)
  have g : Seq readCtx (imp (triple 70 71 72 60 67 62) (mul 60 67 62)) :=
    ((c.second.second.inst 60 (by decide)).inst 67 (by decide)).inst 62 (by decide)
  apply Seq.obtainEx y _ (fresh (by decide)) (by decide)
  have b : Seq (label 72 62::readCtx) (label 72 62) := Seq.top
  have r := g.weak.mp (Seq.pair a.first.weak (Seq.pair a.second.weak b))
  exact eqMove ((f.weak.mp r).mp Seq.top.weak.weak) b (by decide)

def readCell : Tree (imp given (imp (pair 60 67) (imp product (all 72
    (imp (cell 70 71 72) (label 72 48)))))) :=
  (Seq.gen 72 readOutput.intro (fresh (by decide))).intro.intro.intro.proof

private def cellCtx := [cell 70 71 73,cell 70 71 72,given]
private def deterministic : Seq (pair 60 67::cellCtx) (eq 72 73) := by
  let Γ := pair 60 67::cellCtx
  have h : Seq Γ given := Seq.top.weak.weak.weak
  have p : Seq Γ (pair 60 67) := Seq.top
  have c : Seq Γ (cell 70 71 72) := Seq.top.weak.weak
  have d : Seq Γ (cell 70 71 73) := Seq.top.weak
  have e := ((Seq.mp.liftTree readPair).mp h.second.first).mp p
  have t : Seq Γ (imp (conj (elt 60) (elt 67)) (ex 48 product)) :=
    (h.second.second.second.first.inst 60 (by decide)).inst 67 (by decide)
  have u : Seq Γ (imp (label 72 48) (imp (label 73 48) (eq 72 73))) :=
    ((h.first.second.second.second.inst 48 (by decide)).inst 72 (by decide)).inst 73 (by decide)
  have k := ((Seq.mp.liftTree readCell).mp h).mp p
  apply Seq.obtainEx (t.mp (Seq.pair e.first.second e.second.second)) _
    (fresh (by decide)) (by decide)
  have a := k.weak.mp (Seq.top : Seq (product::Γ) product)
  have b : Seq (product::Γ) (imp (cell 70 71 73) (label 73 48)) := a.inst 73 (by decide)
  exact (u.weak.mp (a.spec.mp c.weak)).mp (b.mp d.weak)

private def unique : Tree (imp given single) := by
  have h : Seq cellCtx given := Seq.top.weak.weak
  have c : Seq cellCtx (cell 70 71 73) := Seq.top
  have p := ((Seq.mp.liftTree choosePair).mp h.first.first).mp c.first
  have r : Seq cellCtx (eq 72 73) := by
    apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx Seq.top (deterministic.intro.weak.weak.mp Seq.top) (fresh (by decide)) (by decide)
  have x := Seq.gen 73 r.intro.intro (fresh (by decide))
  have y := Seq.gen 72 x (fresh (by decide))
  have z := Seq.gen 71 y (fresh (by decide))
  exact (Seq.gen 70 z (fresh (by decide))).intro.proof

def derive : Tree (imp Reduction.data (imp Reduction.positive laws)) := by
  let Γ := [Reduction.positive,Reduction.data]
  have h : Seq Γ Reduction.data := Seq.top.weak
  have d := ((Seq.mp.liftTree prepare).mp h).mp (Seq.top : Seq Γ Reduction.positive)
  exact (Seq.pair ((Seq.mp.liftTree existence).mp d)
    ((Seq.mp.liftTree unique).mp d)).intro.intro.proof

end LTF.C.Hilbert.Readout.Table
