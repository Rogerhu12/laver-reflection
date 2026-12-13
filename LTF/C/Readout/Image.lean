import LTF.C.Readout.Half
import LTF.C.Readout.RightOrbit

/-!
# Right powers in the image of the first row

The common column witnesses a return for the image orbit. For the
right powers the new generator is g*g. Two consecutive original
transitions g*x=y and g*y=z force the image transition (g*g)*y=z.
-/
namespace LTF.C.Hilbert.Readout.Image
open Formula
open Descent (edge I)
open Stage (elt g mul)
open Right (P)
open Orbit (Q)
open Kernel (kills)
open OrbitClosure (hit)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def returned := conj (kills g 65) (kills 65 65)

def returns : Tree (imp Reduction.data (imp Half.marked returned)) := by
  let Γ := [Half.marked,Reduction.data]
  have h : Seq Γ Reduction.data := Seq.top.weak
  have c : Seq Γ Half.marked := Seq.top
  have t := ((Seq.mp.liftTree Column.inputs).mp h).first
  have u : Seq Γ (imp (hit g) (imp (neg (eq g I)) (kills g 65))) :=
    c.second.second.inst g (by decide)
  have v : Seq Γ (imp (hit 65) (imp (neg (eq 65 I)) (kills 65 65))) :=
    c.second.second.inst 65 (by decide)
  exact (Seq.pair ((u.mp t.first).mp t.second.second)
    ((v.mp c.second.first.first).mp c.second.first.second.second)).intro.intro.proof

def rule := all 64 (imp (mul g g 64) (all 60 (imp (elt 60) (all 61
  (imp (mul g 60 61) (all 62 (imp (mul g 61 62) (mul 64 61 62))))))))

private def ctx := [mul g 61 62,mul g 60 61,elt 60,mul g g 64,Reduction.data]

private def shift : Seq ctx (mul 64 61 62) := by
  have h : Seq ctx Reduction.data := Seq.top.weak.weak.weak.weak
  have s : Seq ctx (mul g g 64) := Seq.top.weak.weak.weak
  have a : Seq ctx (mul g 60 61) := Seq.top.weak
  have e := h.second.first.first.second
  have ld : Seq ctx (imp (conj (elt g) (conj (elt g) (elt 60)))
      (all 44 (all 45 (all 46 (imp (conj (mul g g 44)
        (conj (mul g 60 45) (mul g 60 46)))
        (all 47 (imp (mul g 46 47) (mul 44 45 47)))))))) :=
    ((h.second.first.second.second.second.inst g (by decide)).inst g (by decide)).inst 60
      (by decide)
  have k := ld.mp (Seq.pair e (Seq.pair e Seq.top.weak.weak))
  have q : Seq ctx (imp (conj (mul g g 64) (conj (mul g 60 61) (mul g 60 61)))
      (all 47 (imp (mul g 61 47) (mul 64 61 47)))) :=
    ((k.inst 64 (by decide)).inst 61 (by decide)).inst 61 (by decide)
  have z : Seq ctx (imp (mul g 61 62) (mul 64 61 62)) :=
    (q.mp (Seq.pair s (Seq.pair a a))).inst 62 (by decide)
  exact z.mp Seq.top

def transport : Tree (imp Reduction.data rule) := by
  have t : Seq [Reduction.data] rule := by
    apply Seq.gen 64 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 60 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 61 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 62 _ (fresh (by decide))
    exact shift.intro
  exact t.intro.proof

def initAt := all 4 (imp (vacuous 4)
  (all 5 (imp (succAt 4 5) (all 15 (imp (edge P 5 15) (eq 15 64))))))
def initial := all 64 (imp (mul g g 64) initAt)

private def startCtx := [edge P 5 15,succAt 4 5,vacuous 4,mul g g 64,Reduction.data]

private def initValue : Seq startCtx (eq 15 64) := by
  have h : Seq startCtx Reduction.data := Seq.top.weak.weak.weak.weak
  have a := h.second.second.second.first
  have p : Seq startCtx (edge P 5 15) := Seq.top
  have r := (a.second.second.second.spec.spec.mp
    (Seq.top.weak : Seq startCtx (succAt 4 5))).spec.mp p
  have z := (a.first.second.second.spec.mp
    (Seq.top.weak.weak : Seq startCtx (vacuous 4))).second.second
  have w : Seq startCtx (imp (edge P 4 13) (eq 13 g)) := z.inst 13 (by decide)
  have l : Seq startCtx (imp (edge Right.L 13 15) (conj (elt 13) (mul g 13 15))) :=
    (a.first.second.first.inst 13 (by decide)).inst 15 (by decide)
  have b : Seq startCtx (mul g g 15) := by
    apply Seq.obtainEx r _ (fresh (by decide)) (by decide)
    have y : Seq (Right.prevPower::startCtx) Right.prevPower := Seq.top
    exact eqMove (w.weak.mp y.first) (l.weak.mp y.second).second (by decide)
  have f := (Seq.mp.liftTree Kernel.functional).mp h.second.first.second.first
  have k : Seq startCtx (imp (conj (elt g) (elt g)) (all 45 (all 46
      (imp (mul g g 45) (imp (mul g g 46) (eq 45 46)))))) :=
    (f.inst g (by decide)).inst g (by decide)
  have e := h.second.first.first.second
  have t : Seq startCtx (imp (mul g g 15) (imp (mul g g 64) (eq 15 64))) :=
    ((k.mp (Seq.pair e e)).inst 15 (by decide)).inst 64 (by decide)
  exact (t.mp b).mp Seq.top.weak.weak.weak

def origin : Tree (imp Reduction.data initial) := by
  have z : Seq [Reduction.data] initial := by
    apply Seq.gen 64 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 15 _ (fresh (by decide))
    exact initValue.intro
  exact z.intro.proof

def entry := conj (edge P 4 14) (conj (mul g 14 15) (mul 64 14 15))
def moveAt := all 16 (all 4 (imp (succAt 16 4)
  (all 5 (imp (succAt 4 5) (all 15 (imp (edge P 5 15) (ex 14 entry)))))))
def step := all 64 (imp (mul g g 64) moveAt)

private def args := [edge P 5 15,succAt 4 5,succAt 16 4,mul g g 64,Reduction.data]
private def prev := conj (edge P 4 14) (edge Right.L 14 15)
private def twice := conj (edge P 16 13) (edge Right.L 13 14)

private def predecessor : Seq args (ex 14 prev) := by
  have d : Seq args Reduction.data := Seq.top.weak.weak.weak.weak
  have k := d.second.second.second.first.second.second.second
  have b := (k.spec.spec.mp (Seq.top.weak : Seq args (succAt 4 5))).spec.mp
    (Seq.top : Seq args (edge P 5 15))
  apply Seq.deny _ b.weak
  have t : Seq (all 14 (neg prev)::args) (all 14 (neg prev)) := Seq.top
  exact Seq.gen 13 (t.inst 13 (by decide)) (fresh (by decide))

private def predecessor₂ : Seq (prev::args) (ex 13 twice) := by
  let Γ := prev::args
  have d : Seq Γ Reduction.data := Seq.top.weak.weak.weak.weak.weak
  have k := d.second.second.second.first.second.second.second
  have a : Seq Γ (imp (succAt 16 4) (all 15 (imp (edge P 4 15)
      (ex 13 (conj (edge P 16 13) (edge Right.L 13 15)))))) :=
    (k.inst 16 (by decide)).inst 4 (by decide)
  have b : Seq Γ (imp (edge P 4 14) (ex 13 twice)) :=
    (a.mp Seq.top.weak.weak.weak).inst 14 (by decide)
  have p : Seq Γ prev := Seq.top
  exact b.mp p.first

private def bridge : Seq (twice::prev::args) entry := by
  let Γ := twice::prev::args
  have d : Seq Γ Reduction.data := Seq.top.weak.weak.weak.weak.weak.weak
  have m : Seq Γ (mul g g 64) := Seq.top.weak.weak.weak.weak.weak
  have p : Seq Γ prev := Seq.top.weak
  have q : Seq Γ twice := Seq.top
  have l := d.second.second.second.first.first.second.first
  have b : Seq Γ (imp (edge Right.L 13 14) (conj (elt 13) (mul g 13 14))) :=
    (l.inst 13 (by decide)).inst 14 (by decide)
  have c : Seq Γ (imp (edge Right.L 14 15) (conj (elt 14) (mul g 14 15))) :=
    (l.inst 14 (by decide)).inst 15 (by decide)
  have x := b.mp q.second
  have y := (c.mp p.second).second
  have t := ((Seq.mp.liftTree transport).mp d).spec.mp m
  have u : Seq Γ (imp (elt 13) (all 61 (imp (mul g 13 61)
      (all 62 (imp (mul g 61 62) (mul 64 61 62)))))) :=
    t.inst 13 (by decide)
  have v : Seq Γ (imp (mul g 13 14) (all 62 (imp (mul g 14 62) (mul 64 14 62)))) :=
    (u.mp x.first).inst 14 (by decide)
  have w : Seq Γ (imp (mul g 14 15) (mul 64 14 15)) :=
    (v.mp x.second).inst 15 (by decide)
  exact Seq.pair p.first (Seq.pair y (w.mp y))

/-- Both successor guards use the actual right-power domain. No prior
choice of a graph for the generator g*g is required. -/
def advance : Tree (imp Reduction.data step) := by
  have r : Seq (prev::args) entry :=
    Seq.obtainEx predecessor₂ bridge (fresh (by decide)) (by decide)
  have n : Seq [Reduction.data] step := by
    apply Seq.gen 64 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 16 _ (fresh (by decide))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 15 _ (fresh (by decide))
    apply Seq.intro
    exact Seq.obtainEx predecessor (Seq.witness 14 r) (fresh (by decide)) (by decide)
  exact n.intro.proof

namespace Row

def value (i x : Nat) := ex 66 (conj (edge Q i 66) (mul g 66 x))
def start := all 4 (imp (vacuous 4) (all 68 (iff (value 4 68) (mul g g 68))))
def next := all 4 (all 5 (imp (succAt 4 5)
  (all 68 (imp (value 4 68) (all 69 (iff (value 5 69) (mul 68 64 69)))))))

private def input := conj Reduction.data (conj (mul g g 64) (elt 64))

def baseProof : Tree (imp Reduction.data start) := by
  let Γ := [vacuous 4,Reduction.data]
  have h : Seq Γ Reduction.data := Seq.top.weak
  have z := h.second.second.second.first.first.second.second.spec.mp
    (Seq.top : Seq Γ (vacuous 4))
  have e : Seq Γ (imp (edge Q 4 66) (eq 66 g)) := z.second.first.inst 66 (by decide)
  have a : Seq (value 4 68::Γ) (mul g g 68) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let v := conj (edge Q 4 66) (mul g 66 68)
    have p : Seq (v::value 4 68::Γ) v := Seq.top
    exact eqMove (e.weak.weak.mp p.first) p.second (by decide)
  have b : Seq (mul g g 68::Γ) (value 4 68) := by
    apply Seq.deny (Seq.pair z.first.weak (Seq.top : Seq (mul g g 68::Γ) (mul g g 68))).weak
    let t := all 66 (neg (conj (edge Q 4 66) (mul g 66 68)))
    exact (Seq.top : Seq (t::mul g g 68::Γ) t).inst g (by decide)
  have m := Seq.gen 68 (Seq.pair a.intro b.intro) (fresh (by decide))
  exact (Seq.gen 4 m.intro (fresh (by decide))).intro.proof

private def old := conj (edge Q 4 66) (mul g 66 68)
private def ctx := [old,succAt 4 5,input]

private def prior : Seq ctx (conj (elt 66) (elt 68)) := by
  have h : Seq ctx input := Seq.top.weak.weak
  have p : Seq ctx old := Seq.top
  have b := ((Seq.mp.liftTree LeftGraph.derive).mp h.first).second.first
  have k : Seq ctx (imp (edge Q 4 66) (elt 66)) :=
    (b.inst 4 (by decide)).inst 66 (by decide)
  have e : Seq ctx (imp (conj (elt g) (elt 66)) (all 49 (imp (mul g 66 49) (elt 49)))) :=
    (((Seq.mp.liftTree Distribution.outputs).mp h.first.second.first.second.first).second.inst g
      (by decide)).inst 66 (by decide)
  have c := h.first.second.first.first.second
  have x : Seq ctx (imp (mul g 66 68) (elt 68)) :=
    (e.mp (Seq.pair c (k.mp p.first))).inst 68 (by decide)
  exact Seq.pair (k.mp p.first) (x.mp p.second)

private def recurrence : Seq ctx (all 67 (iff (edge Q 5 67) (mul 66 g 67))) := by
  have h : Seq ctx input := Seq.top.weak.weak
  have t := ((Seq.mp.liftTree LeftGraph.derive).mp h.first).second.second.second
  have r : Seq ctx (imp (edge Q 4 66)
      (all 5 (imp (succAt 4 5) (all 4 (iff (edge Q 5 4) (mul 66 g 4)))))) :=
    (t.inst 4 (by decide)).inst 66 (by decide)
  have k : Seq ctx (iff (edge Q 5 67) (mul 66 g 67)) :=
    ((r.mp Seq.top.first).spec.mp Seq.top.weak).inst 67 (by decide)
  exact Seq.gen 67 k (fresh (by decide))

private def item := conj (edge Q 5 67) (mul g 67 69)
private def changeName : Tree (imp (value 5 69) (ex 67 item)) := by
  have a : Seq [value 5 69] (value 5 69) := Seq.top
  have r : Seq [value 5 69] (ex 67 item) := by
    apply Seq.deny _ a.weak
    have n : Seq [all 67 (neg item),value 5 69] (all 67 (neg item)) := Seq.top
    exact Seq.gen 66 (n.inst 66 (by decide)) (fresh (by decide))
  exact r.intro.proof

private def forward : Seq ctx (all 69 (imp (value 5 69) (mul 68 64 69))) := by
  have h : Seq ctx input := Seq.top.weak.weak
  have e := h.first.second.first.first.second
  have a : Seq ctx old := Seq.top
  have l : Seq ctx (imp (conj (elt g) (conj (elt 66) (elt g)))
      (all 44 (all 45 (all 46 (imp (conj (mul g 66 44)
        (conj (mul g g 45) (mul 66 g 46)))
        (all 47 (imp (mul g 46 47) (mul 44 45 47)))))))) :=
    ((h.first.second.first.second.second.second.inst g (by decide)).inst 66
      (by decide)).inst g (by decide)
  have t := l.mp (Seq.pair e (Seq.pair prior.first e))
  have u : Seq ctx (imp (conj (mul g 66 68) (conj (mul g g 64) (mul 66 g 67)))
      (all 47 (imp (mul g 67 47) (mul 68 64 47)))) :=
    ((t.inst 68 (by decide)).inst 64 (by decide)).inst 67 (by decide)
  have k : Seq ctx (imp (value 5 69) (ex 67 item)) := Seq.mp.liftTree changeName
  have b : Seq (item::ctx) item := Seq.top
  have w := recurrence.spec.first.weak.mp b.first
  have y : Seq (item::ctx) (imp (mul g 67 69) (mul 68 64 69)) :=
    (u.weak.mp (Seq.pair a.second.weak (Seq.pair h.second.first.weak w))).inst 69 (by decide)
  have r : Seq ctx (imp (ex 67 item) (mul 68 64 69)) := by
    apply Seq.intro
    exact Seq.obtainEx Seq.top ((y.mp b.second).intro.weak.weak.mp Seq.top)
      (fresh (by decide)) (by decide)
  exact Seq.gen 69 (Seq.intro (r.weak.mp (k.weak.mp Seq.top))) (fresh (by decide))

private def image : Seq ctx (ex 43 (value 5 43)) := by
  have h : Seq ctx input := Seq.top.weak.weak
  have t := h.first.second.first.second.first
  have p : Seq ctx (imp (conj (elt 66) (elt g)) (ex 48 (mul 66 g 48))) :=
    (((Seq.mp.liftTree Distribution.outputs).mp t).first.inst 66 (by decide)).inst g (by decide)
  have b : Seq ctx (iff (edge Q 5 48) (mul 66 g 48)) := recurrence.inst 48 (by decide)
  have r := ((Seq.mp.liftTree LeftGraph.derive).mp h.first).second.first
  have v : Seq ctx (imp (edge Q 5 48) (elt 48)) :=
    (r.inst 5 (by decide)).inst 48 (by decide)
  let prod := conj (elt 43)
    (conj (mul g 48 43) (all 44 (imp (mul g 48 44) (eq 43 44))))
  have u : Seq ctx (imp (conj (elt g) (elt 48)) (ex 43 prod)) :=
    (t.inst g (by decide)).inst 48 (by decide)
  apply Seq.obtainEx (p.mp (Seq.pair prior.first h.first.second.first.first.second))
    _ (fresh (by decide)) (by decide)
  let Γ := mul 66 g 48::ctx
  have a : Seq Γ (edge Q 5 48) := b.second.weak.mp Seq.top
  have x := h.first.second.first.first.second
  apply Seq.obtainEx (u.weak.mp (Seq.pair x.weak (v.weak.mp a))) _ (fresh (by decide)) (by decide)
  have m : Seq (prod::Γ) prod := Seq.top
  apply Seq.witness 43
  apply Seq.deny (Seq.pair a.weak m.second.first).weak
  let k := all 66 (neg (conj (edge Q 5 66) (mul g 66 43)))
  exact (Seq.top : Seq (k::prod::Γ) k).inst 48 (by decide)

private def reverse : Seq ctx (imp (mul 68 64 69) (value 5 69)) := by
  have h : Seq ctx input := Seq.top.weak.weak
  have d := (Seq.mp.liftTree Kernel.functional).mp h.first.second.first.second.first
  have t : Seq ctx (imp (conj (elt 68) (elt 64)) (all 45 (all 46
      (imp (mul 68 64 45) (imp (mul 68 64 46) (eq 45 46)))))) :=
    (d.inst 68 (by decide)).inst 64 (by decide)
  have y := t.mp (Seq.pair prior.second h.second.second)
  have u : Seq ctx (imp (mul 68 64 43) (imp (mul 68 64 69) (eq 43 69))) :=
    (y.inst 43 (by decide)).inst 69 (by decide)
  have f : Seq ctx (imp (value 5 43) (mul 68 64 43)) := forward.inst 43 (by decide)
  apply Seq.intro
  apply Seq.obtainEx image.weak _ (fresh (by decide)) (by decide)
  let Γ := value 5 43::mul 68 64 69::ctx
  have a : Seq Γ (value 5 43) := Seq.top
  exact eqMove ((u.weak.weak.mp (f.weak.weak.mp a)).mp Seq.top.weak) a (by decide)

def traversal : Tree (imp input next) := by
  have both : Seq ctx (all 69 (iff (value 5 69) (mul 68 64 69))) :=
    Seq.gen 69 (Seq.pair forward.spec reverse) (fresh (by decide))
  have t : Seq [input] next := by
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.gen 5 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 68 _ (fresh (by decide))
    apply Seq.intro
    exact Seq.obtainEx Seq.top (both.intro.weak.weak.mp Seq.top) (fresh (by decide)) (by decide)
  exact t.intro.proof

def bound : Tree (imp Reduction.data (imp Half.marked (value 1 I))) := by
  let Γ := [Half.marked,Reduction.data]
  have h : Seq Γ Reduction.data := Seq.top.weak
  have c : Seq Γ Half.marked := Seq.top
  have r := ((Seq.mp.liftTree returns).mp h).mp c
  have t : Seq Γ (value 1 I) := by
    apply Seq.deny (Seq.pair c.first r.first).weak
    let b := all 66 (neg (conj (edge Q 1 66) (mul g 66 I)))
    exact (Seq.top : Seq (b::Γ) b).inst 65 (by decide)
  exact t.intro.intro.proof

end Row

def chosen := conj (mul g g 64) (elt 64)

private def select : Tree (imp Reduction.data (ex 64 chosen)) := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have d := h.second.first
  have a : Seq [Reduction.data] (imp (conj (elt g) (elt g)) (ex 43
      (conj (elt 43) (conj (mul g g 43) (all 44 (imp (mul g g 44) (eq 43 44))))))) :=
    (d.second.first.inst g (by decide)).inst g (by decide)
  have k : Seq [Reduction.data] (ex 64 chosen) := by
    apply Seq.obtainEx (a.mp (Seq.pair d.first.second d.first.second)) _
      (fresh (by decide)) (by decide)
    let b := conj (elt 43) (conj (mul g g 43) (all 44 (imp (mul g g 44) (eq 43 44))))
    have q : Seq [b,Reduction.data] b := Seq.top
    apply Seq.deny (Seq.pair q.second.first q.first).weak
    let u := all 64 (neg chosen)
    exact (Seq.top : Seq [u,b,Reduction.data] u).inst 43 (by decide)
  exact k.intro.proof

def laws := conj chosen (conj (Row.value 1 I)
  (conj Row.start (conj Row.next (conj initAt moveAt))))

/-- The image return and the shift of P have the very same generator,
witnessed in slot 64. Slot 1 remains the index of the common column. -/
def derive : Tree (imp Reduction.data (imp Half.marked (ex 64 laws))) := by
  let Γ := [Half.marked,Reduction.data]
  have h : Seq Γ Reduction.data := Seq.top.weak
  have b := ((Seq.mp.liftTree Row.bound).mp h).mp (Seq.top : Seq Γ Half.marked)
  have k := (Seq.mp.liftTree select).mp h
  have r : Seq Γ (ex 64 laws) := by
    apply Seq.obtainEx k _ (fresh (by decide)) (by decide)
    have v : Seq (chosen::Γ) chosen := Seq.top
    have t := ((Seq.mp.liftTree Row.traversal).mp (Seq.pair h.weak v))
    have p := (Seq.mp.liftTree Row.baseProof).mp h
    have m := ((Seq.mp.liftTree origin).mp h).spec.weak.mp v.first
    have n := ((Seq.mp.liftTree advance).mp h).spec.weak.mp v.first
    exact Seq.witness 64 (Seq.pair v (Seq.pair b.weak (Seq.pair p.weak
      (Seq.pair t (Seq.pair m n)))))
  exact r.intro.intro.proof

end LTF.C.Hilbert.Readout.Image
