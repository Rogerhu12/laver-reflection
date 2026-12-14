import LTF.B.FromTape.IterateGenerate
import LTF.B.FromTape.IteratePlus

/-! Recover the original addZ witnesses from ArithGraph.addition.
The independently derived induction invariant is also applied to
the final graph entry to prove naturalness of the output. -/
namespace LTF.B.FromTape.Iterate.Reverse
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Body.Witness.Index (sound)
open Body.Witness (Arrow functionAt)
open Assemble (ordered pairs oldPairs total finalValue graph normalized implementation)

def recoverPairs : Arrow (Formula.succAt 0 1) (imp pairs oldPairs) := by
  let Δ := [mem 8 2,pairs,Formula.succAt 0 1]
  let cell := conj (leq 9 0) (conj (nat 10) ordered)
  have m : Seq Δ (mem 8 2) := Seq.top
  have f : Seq Δ pairs := Seq.top.weak
  have s : Seq Δ (Formula.succAt 0 1) := Seq.top.weak.weak
  have d : Seq Δ (iff (interval 9) (leq 9 0)) := s.inst 9 (by decide)
  have h : Seq (cell::ex 10 cell::Δ) cell := Seq.top
  have u := Seq.witness 9 (Seq.witness 10
    ((d.second.weak.weak.mp h.first).pair h.second.second))
  have a : Seq (ex 10 cell::Δ) (ex 9 (ex 10 (conj (interval 9) ordered))) :=
    Seq.obtainEx Seq.top u (fresh (by decide)) (by decide)
  have b := Seq.obtainEx (f.spec.mp m) a (fresh (by decide)) (by decide)
  exact (Seq.gen 8 b.intro (fresh (by decide))).intro.intro.proof

private def reverseEq : Arrow (eq 11 10) (eq 10 11) := by
  have u : Seq [eq 11 10] (imp (eq 11 12) (eq 10 12)) :=
    (Seq.ax (.eqChange 11 10 (eq 11 12) rfl)).mp Seq.top
  have g := Seq.gen 12 u (fresh (by decide))
  have k : Seq [eq 11 10] (imp (eq 11 11) (eq 10 11)) := g.inst 11 (by decide)
  exact (k.mp (Seq.ax (.refl 11))).intro.proof

def recoverValues : Arrow (Formula.succAt 0 1) (imp total values) := by
  let Δ := [interval 9,total,Formula.succAt 0 1]
  let b := conj (entryAt 11 9 10) (all 11 (imp (query 9 11) (eq 11 10)))
  have m : Seq Δ (interval 9) := Seq.top
  have h : Seq Δ total := Seq.top.weak
  have s : Seq Δ (Formula.succAt 0 1) := Seq.top.weak.weak
  have d : Seq Δ (iff (interval 9) (leq 9 0)) := s.inst 9 (by decide)
  have x : Seq Δ (ex 10 b) := h.spec.mp (d.first.mp m)
  have c : Seq (b::Δ) b := Seq.top
  have r := (Seq.mp.liftTree reverseEq).mp (c.second.spec.weak.mp Seq.top)
  have k := Seq.gen 11 r.intro (fresh (by decide))
  have q := Seq.witness 10 (c.first.pair k)
  have z := Seq.obtainEx x q (fresh (by decide)) (by decide)
  exact (Seq.gen 9 z.intro (fresh (by decide))).intro.intro.proof

private def compose {p q r : Formula} (a : Arrow p q) (b : Arrow q r) : Arrow p r := by
  have h : Seq [p] q := (Seq.mp.liftTree a).mp Seq.top
  exact ((Seq.mp.liftTree b).mp h).intro.proof

private def recoverOldFunction :
    Arrow (conj oldPairs values) (Body.Witness.oldFunction 8 2 1) :=
  sound rfl

private def recoverFunctionNames :
    Arrow (Body.Witness.newFunction 8 2 1) (Body.Witness.newFunction 4 2 1) :=
  sound rfl

private def recoveredFunction :
    Arrow (conj oldPairs values) (Body.Witness.newFunction 4 2 1) :=
  compose recoverOldFunction
    (compose (Body.Witness.functionTo 8 2 1 (by decide)) recoverFunctionNames)

def recoverFunction : Arrow (conj oldPairs values) (fromB (functionAt 4 2 1)) := by
  rw [Body.Witness.independentFunction]
  exact recoveredFunction

private def lastNatural : Arrow frame (imp Range.start (imp addSteps
    (imp finalValue (nat 32)))) := by
  let Δ := [finalValue,addSteps,Range.start,frame]
  have y : Seq Δ finalValue := Seq.top
  have a : Seq Δ addSteps := Seq.top.weak
  have z : Seq Δ Range.start := Seq.top.weak.weak
  have f : Seq Δ frame := Seq.top.weak.weak.weak
  have t : Seq Δ (iff (interval 0) (leq 0 0)) := f.second.first.inst 0 (by decide)
  have m := t.second.mp (Seq.intro (Seq.ax (.refl 0)))
  have u := (((Seq.mp.liftTree Range.allValues).mp f).mp z).mp a
  have v : Seq Δ (Range.outputs 0) := (u.inst 0 (by decide)).mp m
  exact ((v.inst 32 (by decide)).mp y).intro.intro.intro.intro.proof

private def succ : Arrow (Formula.succAt 0 1) (Body.Witness.successor 0 1 4) := sound rfl
private def zero : Arrow (vacuous 3) (all 4 (neg (mem 4 3))) := sound rfl
private def seed : Arrow (ex 21 (Range.first 21))
    (ex 4 (conj (eq 31 4) (entryAt 5 3 4))) := sound rfl
private def last : Arrow finalValue (entryAt 4 0 32) := sound rfl
private def tail : Arrow (samples addition) (fromB rawStep) := sound rfl

def conclusion := conj (fromB rawAdd) (nat 32)
private def evidence := conj (nat 31) (conj (Formula.succAt 0 1) (conj (nat 0) graph))

private def opened : Arrow evidence conclusion := by
  let cell := conj (vacuous 3) (conj (query 3 21) (eq 31 21))
  let Δ := [cell,ex 21 cell,evidence]
  have h : Seq Δ evidence := Seq.top.weak.weak
  have x := h.first
  have d := h.second.first
  have n := h.second.second.first
  have t := h.second.second.second
  have a := t.second.second.second.first
  have z := t.second.second.second.second
  have p := ((Seq.mp.liftTree recoverPairs).mp d).mp t.first
  have v := ((Seq.mp.liftTree recoverValues).mp d).mp t.second.first
  have b := (Seq.mp.liftTree recoverFunction).mp (p.pair v)
  have f : Seq Δ frame := n.pair (d.pair v)
  have w := (Seq.mp.liftTree tail).mp (((Seq.mp.liftTree Generate.recover).mp f).mp a)
  have c : Seq Δ cell := Seq.top
  have i : Seq Δ (ex 21 (Range.first 21)) := Seq.witness 21 (c.second.second.pair c.second.first)
  have o := (Seq.mp.liftTree zero).mp c.first
  have q := (Seq.mp.liftTree seed).mp i
  have l := (Seq.mp.liftTree last).mp z
  have j := (Seq.mp.liftTree succ).mp d
  have r : Seq Δ (fromB rawBody) := j.pair (b.pair (o.pair (q.pair (l.pair w))))
  have full : Seq Δ (fromB rawAdd) := by
    rw [rawAdd_shape]
    exact Seq.witness 1 (Seq.witness 2 (Seq.witness 3 r))
  have init : Seq Δ Range.start := x.pair (c.first.pair i)
  have y := ((((Seq.mp.liftTree lastNatural).mp f).mp init).mp a).mp z
  have out : Seq [ex 21 cell,evidence] conclusion :=
    Seq.obtainEx Seq.top (full.pair y) (fresh (by decide)) (by decide)
  have g : Seq [evidence] evidence := Seq.top
  have start := g.second.second.second.second.second.first
  exact (Seq.obtainEx start out (fresh (by decide)) (by decide)).intro.proof

private def closeAtSuccessor :
    Seq [Formula.succAt 0 1,graph,normalized] conclusion := by
  let Δ := [Formula.succAt 0 1,graph,normalized]
  have h : Seq Δ normalized := Seq.top.weak.weak
  have s : Seq Δ (Formula.succAt 0 1) := Seq.top
  have g : Seq Δ graph := Seq.top.weak
  have a : Seq Δ evidence := h.first.pair (s.pair (h.second.first.pair g))
  exact (Seq.mp.liftTree opened).mp a

private def closeAtGraph : Seq [graph,normalized] conclusion := by
  have h : Seq [graph,normalized] normalized := Seq.top.weak
  have d : Seq [graph,normalized] (ex 1 (Formula.succAt 0 1)) :=
    (Seq.mp.liftTree Generate.successorDomain).mp h.second.first
  exact Seq.obtainEx d closeAtSuccessor (fresh (by decide)) (by decide)

private def close : Arrow normalized conclusion := by
  have h : Seq [normalized] normalized := Seq.top
  exact (Seq.obtainEx h.second.second closeAtGraph
    (fresh (by decide)) (by decide)).intro.proof

def result : Arrow implementation conclusion := by
  have d : Arrow implementation normalized := sound rfl
  have u : Seq [implementation] normalized := (Seq.mp.liftTree d).mp Seq.top
  exact ((Seq.mp.liftTree close).mp u).intro.proof

#check result
#print axioms result

end LTF.B.FromTape.Iterate.Reverse
