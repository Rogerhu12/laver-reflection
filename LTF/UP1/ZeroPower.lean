import LTF.U1.Orbit
import LTF.C.Ordered
import LTF.C.SlotPair

/-!
# The initial power graph for P05

A singleton graph with the entry (0,1) witnesses the translated
exponentiation predicate. The graph is a set obtained by pairing.
In particular its totality clause includes uniqueness against arbitrary
other entries, proved by injectivity of ordered pairs.
-/
namespace LTF.UP1
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)
open OpenB (read)
open EntryCanon (query)
open Ordered (op)
open Restriction (unordered)

namespace ZeroPower

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def convert {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : Alpha.check 96 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound _ _ _ h)).mp d

private def reverse {x y : Nat} {Γ : List Formula} (e : Seq Γ (eq x y)) :
    Seq Γ (eq y x) := by
  apply Seq.raa (Seq.ax (.refl y))
  have n : Seq (neg (eq y x)::Γ) (neg (eq y x)) := Seq.top
  simpa [Formula.change] using eqMove e.weak n rfl

private def point := conj (vacuous 156) (succAt 156 111)
private def natural (i : Nat) := inductiveAtZero.change 0 i
private def numbers := conj (natural 156) (natural 111)
private def one (i x : Nat) := neg (all i (imp (vacuous i) (neg (succAt i x))))
private def two := read (B.ArithGraph.numeral 2 (158 : Fin 160))

private def ordinals : Rule point numbers := by
  have h : Seq [point] point := Seq.top
  have b : Seq [point] (imp (vacuous 156) (natural 156)) :=
    (Seq.mp.liftTree Induction.natBase).inst 156 (by decide)
  have k : Seq [point] (imp (natural 156) (all 5 (imp (succAt 156 5) (natural 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 156 (by decide)
  have d : Seq [point] (imp (succAt 156 111) (natural 111)) :=
    (k.mp (b.mp h.first)).inst 111 (by decide)
  exact (Seq.pair (b.mp h.first) (d.mp h.second)).intro.proof

private def base : Rule point (one 0 111) := by
  have h : Seq [point] point := Seq.top
  let p := all 0 (imp (vacuous 0) (neg (succAt 0 111)))
  have t : Seq [p,point] p := Seq.top
  exact (Seq.deny h.second.weak ((t.inst 156 (by decide)).mp h.first.weak)).intro.proof

private def baseTwo : Rule point (ex 158 (conj two (natural 158))) := by
  have h : Seq [point] point := Seq.top
  have n := ((Seq.mp.liftTree ordinals).mp h).second
  let t := Tree.generalize 0 Orbit.successorExists
  have m : Seq [point] (imp (natural 111) (ex 5 (succAt 111 5))) :=
    (Seq.mp.liftTree t).inst 111 (by decide)
  have s : Seq [point] (ex 158 (succAt 111 158)) := convert (m.mp n) (by decide)
  have k : Seq [point] (imp (natural 111) (all 5 (imp (succAt 111 5) (natural 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 111 (by decide)
  have u : Seq [point] (imp (succAt 111 158) (natural 158)) :=
    (k.mp n).inst 158 (by decide)
  have d : Seq [point] (one 1 111) := convert ((Seq.mp.liftTree base).mp h) (by decide)
  let p := all 0 (imp (one 1 0) (neg (succAt 0 158)))
  let Γ := [succAt 111 158,point]
  have q : Seq (p::Γ) (imp (one 1 111) (neg (succAt 111 158))) :=
    (Seq.top : Seq (p::Γ) p).inst 111 (by decide)
  have a : Seq Γ (succAt 111 158) := Seq.top
  have b : Seq Γ two := Seq.deny a.weak (q.mp d.weak.weak)
  have w := Seq.witness 158 (Seq.pair b (u.weak.mp a))
  exact (Seq.obtainEx s w (fresh (by decide)) (by decide)).intro.proof

private def singletonGraph := unordered 160 30 30 39
private def pair := op 30 156 111
private def ctx := [singletonGraph,pair,point]

private def singletonLaw : Seq ctx (all 39 (imp (mem 39 160) (eq 39 30))) := by
  have h : Seq ctx singletonGraph := Seq.top
  have t : Seq (mem 39 160::ctx) (imp (neg (eq 39 30)) (eq 39 30)) :=
    h.spec.first.weak.mp Seq.top
  exact Seq.gen 39 (Seq.raa (t.weak.mp Seq.top) Seq.top).intro (fresh (by decide))

private def cell : Seq ctx (query 160 156 111) := by
  have h : Seq ctx singletonGraph := Seq.top
  have p : Seq ctx pair := Seq.top.weak
  have m : Seq ctx (iff (mem 30 160) (imp (neg (eq 30 30)) (eq 30 30))) :=
    h.inst 30 (by decide)
  have b := m.second.mp (Seq.intro (Seq.ax (.refl 30)))
  exact convert (Seq.witness 30 (Seq.pair b p)) (by decide)

private def pairs := read (B.ArithGraph.pairsOnly (160 : Fin 161) 156)
private def single := read (B.ArithGraph.totalSingle (160 : Fin 161) 156)
private def start := read (B.ArithGraph.starts (fun _ a => B.ArithGraph.numeral 1 a)
  (158 : Fin 161) 160)
private def steps := read (B.ArithGraph.steps (fun w a b => B.ArithGraph.multiplication a w b)
  (158 : Fin 161) 156 160)
private def output := read (B.ArithGraph.entry (160 : Fin 161) 156 111)

private def pairsProof : Seq ctx pairs := by
  have h : Seq ctx point := Seq.top.weak.weak
  have n := ((Seq.mp.liftTree ordinals).mp h).second
  let Γ := mem 39 160::ctx
  have p : Seq Γ pair := Seq.top.weak.weak
  have x : Seq Γ (eq 39 30) := singletonLaw.spec.weak.mp Seq.top
  have a : Seq Γ (op 39 156 111) := eqMove (reverse x) p (by decide)
  have b : Seq Γ (le 156 156) := Seq.intro (Seq.ax (.refl 156))
  let r := conj (le 40 156) (conj (natural 41) (op 39 40 41))
  let q := conj (le 156 156) (conj (natural 41) (op 39 156 41))
  have v : Seq Γ (ex 41 q) := by
    apply Seq.deny (Seq.pair b (Seq.pair n.weak a)).weak
    exact (Seq.top : Seq (all 41 (neg q)::Γ) (all 41 (neg q))).inst 111 (by decide)
  have w : Seq Γ (ex 40 (ex 41 r)) := by
    apply Seq.deny v.weak
    let f := all 40 (neg (ex 41 r))
    exact (Seq.top : Seq (f::Γ) f).inst 156 (by decide)
  exact convert (Seq.gen 39 w.intro (fresh (by decide))) (by decide)

private def unique : Seq ctx (all 39 (all 41 (imp (query 160 39 41) (eq 41 111)))) := by
  let t := Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject)))
  have b : Seq ctx (imp (op 30 39 41) (imp pair (conj (eq 39 156) (eq 41 111)))) :=
    ((((Seq.mp.liftTree t).inst 39 (by decide)).inst 41 (by decide)).inst
      156 (by decide)).inst 111 (by decide)
  let m := conj (mem 16 160) (op 16 39 41)
  let Γ := [m,query 160 39 41] ++ ctx
  have z : Seq Γ m := Seq.top
  have p : Seq Γ pair := Seq.top.weak.weak.weak
  have k : Seq Γ (imp (mem 16 160) (eq 16 30)) := singletonLaw.weak.weak.inst 16 (by decide)
  have a : Seq Γ (op 30 39 41) := eqMove (k.mp z.first) z.second (by decide)
  have v : Seq (query 160 39 41::ctx) (eq 41 111) :=
    Seq.obtainEx Seq.top ((b.weak.weak.mp a).mp p).second (fresh (by decide)) (by decide)
  exact Seq.gen 39 (Seq.gen 41 v.intro (fresh (by decide))) (fresh (by decide))

private def singleProof : Seq ctx single := by
  let Γ := le 39 156::ctx
  have h : Seq Γ point := Seq.top.weak.weak.weak
  have n : Seq Γ (neg (mem 39 156)) := h.first.inst 39 (by decide)
  have e : Seq Γ (eq 39 156) := Seq.top.mp n
  have y : Seq Γ (query 160 39 111) := eqMove (reverse e) cell.weak (by decide)
  let p := conj (query 160 39 40) (all 41 (imp (query 160 39 41) (eq 41 40)))
  have w : Seq Γ (ex 40 p) := by
    apply Seq.deny (Seq.pair y unique.spec.weak).weak
    exact (Seq.top : Seq (all 40 (neg p)::Γ) (all 40 (neg p))).inst 111 (by decide)
  exact convert (Seq.gen 39 w.intro (fresh (by decide))) (by decide)

private def startProof : Seq ctx start := by
  have h : Seq ctx point := Seq.top.weak.weak
  have o := (Seq.mp.liftTree base).mp h
  have w := Seq.witness 156 (Seq.witness 111 (Seq.pair h.first (Seq.pair cell o)))
  exact convert w (by decide)

private def stepsProof : Seq ctx steps := by
  have h : Seq ctx point := Seq.top.weak.weak
  have e : Seq ctx (neg (mem 161 156)) := h.first.inst 161 (by decide)
  apply Seq.gen 161 _ (fresh (by decide))
  exact Seq.intro (Seq.boom Seq.top e.weak)

private def graph := conj pairs (conj single (conj start (conj steps output)))

private def singleton : Rule point (ex 160 graph) := by
  have p : Seq [point] (ex 30 pair) :=
    ((Seq.mp.liftTree (Tree.generalize 31 (Tree.generalize 32 SlotPair.pair))).inst
      156 (by decide)).inst 111 (by decide)
  have s : Seq [pair,point] (ex 160 singletonGraph) :=
    convert (((Seq.ax .pair).inst 30 (by decide)).inst 30 (by decide)) (by decide)
  have w : Seq ctx graph := Seq.pair pairsProof (Seq.pair singleProof
    (Seq.pair startProof (Seq.pair stepsProof (convert cell (by decide)))))
  have d := Seq.obtainEx s (Seq.witness 160 w) (fresh (by decide)) (by decide)
  exact (Seq.obtainEx p d (fresh (by decide)) (by decide)).intro.proof

def build : Rule point (pow2 156 111) := by
  have h : Seq [point] point := Seq.top
  have b := (Seq.mp.liftTree baseTwo).mp h
  let z := conj two (natural 158)
  have w : Seq [z,point] z := Seq.top
  have n : Seq [z,point] (nat 158) := convert w.second (by decide)
  have m : Seq [point] (nat 156) := convert ((Seq.mp.liftTree ordinals).mp h).first (by decide)
  have t := (Seq.mp.liftTree singleton).mp h
  have u : Seq [z,point] (read (B.ArithGraph.exponentiation (158 : Fin 160) 156 111)) :=
    Seq.pair n (Seq.pair m.weak t.weak)
  have r := Seq.witness 158 (Seq.pair w.first u)
  exact (Seq.obtainEx b r (fresh (by decide)) (by decide)).intro.proof

def classified : Rule point (dyadic 111) := by
  have h : Seq [point] point := Seq.top
  have m : Seq [point] (nat 156) := convert ((Seq.mp.liftTree ordinals).mp h).first (by decide)
  exact (Seq.witness 156 (Seq.pair m ((Seq.mp.liftTree build).mp h))).intro.proof

end ZeroPower

/-- The exponent zero is a witness for the one-element image. -/
def dyadicOne : Rule (conj (vacuous 156) (succAt 156 111)) (dyadic 111) :=
  ZeroPower.classified

end LTF.UP1
