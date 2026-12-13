import LTF.C.Readout.Witness
import LTF.C.Ordered
import LTF.C.Induction

/-! A ZF computation of the base case of B's arithmetic graph.
The zero-length recursion is realized by the singleton of a Kuratowski pair.
The singleton is shared by the domain, functionality, base and endpoint tests.
Slots 20, 21 and 22 hold the operands and result. -/
namespace LTF.C.Hilbert.Readout.Arithmetic
open LTF Formula
open Restriction (unordered)
open Ordered (op)
open EntryCanon (query)
open Statement (inductiveAtZero)

def natAt (x : Nat) := inductiveAtZero.change 0 x
private def le (i : Nat) := imp (neg (mem i 21)) (eq i 21)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def makePair : Tree (ex 30 (op 30 21 22)) := by
  let a := unordered 17 21 21 19
  let b := unordered 18 21 22 19
  let c := unordered 30 17 18 19
  have x : Seq [] (ex 2 (unordered 2 21 21 3)) :=
    ((Seq.ax .pair).inst 21 (by decide)).inst 21 (by decide)
  have y : Seq [] (ex 2 (unordered 2 21 22 3)) :=
    ((Seq.ax .pair).inst 21 (by decide)).inst 22 (by decide)
  have z : Seq [] (ex 2 (unordered 2 17 18 3)) :=
    ((Seq.ax .pair).inst 17 (by decide)).inst 18 (by decide)
  have r : Seq [] (ex 17 a) := Alpha.convert x (by decide)
  have s : Seq [] (ex 18 b) := Alpha.convert y (by decide)
  have t : Seq [] (ex 30 c) := Alpha.convert z (by decide)
  have w : Seq [] (ex 30 (op 30 21 22)) := by
    apply Seq.obtainEx r _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx s.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx t.weak.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness 30 (Seq.witness 17 (Seq.witness 18
      (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))))
  exact w.proof

private def row := op 30 21 22
private def graph := unordered 23 30 30 19
private def build : Tree (ex 23 graph) := by
  have a : Seq [] (ex 2 (unordered 2 30 30 3)) :=
    ((Seq.ax .pair).inst 30 (by decide)).inst 30 (by decide)
  exact (Alpha.convert (q:=ex 23 graph) a (by decide)).proof

private def data := conj (vacuous 21) (conj (natAt 22) (conj row graph))

private def point : Tree (imp data (query 23 21 22)) := by
  have d : Seq [data] data := Seq.top
  have f : Seq [data] (iff (mem 30 23) (imp (neg (eq 30 30)) (eq 30 30))) :=
    d.second.second.second.inst 30 (by decide)
  have g := f.second.mp (Seq.intro (Seq.ax (.refl 30)))
  have v : Seq [data] (query 23 21 22) := by
    apply Seq.deny (Seq.pair g d.second.second.first).weak
    let t := all 16 (neg (conj (mem 16 23) (op 16 21 22)))
    exact (Seq.top : Seq [t,data] t).inst 30 (by decide)
  exact v.intro.proof

private def contract {p : Formula} {Γ : List Formula} (h : Seq Γ (imp (neg p) p)) :
    Seq Γ p := Seq.raa (h.weak.mp Seq.top) Seq.top

private def pairItem (i a : Nat) := conj (le i) (conj (natAt a) (op 24 i a))
private def pairs := all 24 (imp (mem 24 23) (ex 25 (ex 26 (pairItem 25 26))))

private def pairLaw : Tree (imp data pairs) := by
  let Γ := [mem 24 23,data]
  have d : Seq Γ data := Seq.top.weak
  have f : Seq Γ (iff (mem 24 23) (imp (neg (eq 24 30)) (eq 24 30))) :=
    d.second.second.second.inst 24 (by decide)
  have a := contract (f.first.mp Seq.top)
  have rev : Seq Γ (eq 30 24) := by
    apply Seq.raa (Seq.ax (.refl 30))
    exact eqMove a.weak (Seq.top : Seq (neg (eq 30 24)::Γ) (neg (eq 30 24))) rfl
  have w : Seq Γ (op 24 21 22) := eqMove rev d.second.second.first (by decide)
  have i : Seq Γ (pairItem 21 22) :=
    Seq.pair (Seq.intro (Seq.ax (.refl 21))) (Seq.pair d.second.first w)
  have m : Seq Γ (ex 26 (pairItem 21 26)) := by
    apply Seq.deny i.weak
    let n := all 26 (neg (pairItem 21 26))
    exact (Seq.top : Seq (n::Γ) n).inst 22 (by decide)
  have y : Seq Γ (ex 25 (ex 26 (pairItem 25 26))) := by
    apply Seq.deny m.weak
    let n := all 25 (neg (ex 26 (pairItem 25 26)))
    exact (Seq.top : Seq (n::Γ) n).inst 21 (by decide)
  exact (Seq.gen 24 y.intro (fresh (by decide))).intro.proof

private def en (n i a : Nat) :=
  ex n (conj (mem n 23) (ex (n+1) (ex (n+2)
    (conj (unordered (n+1) i i (n+3))
      (conj (unordered (n+2) i a (n+3)) (unordered n (n+1) (n+2) (n+3)))))))

private def unique : Tree (imp data (imp (en 27 24 26) (eq 26 22))) := by
  let Γ := [en 27 24 26,data]
  have d : Seq Γ data := Seq.top.weak
  have q : Seq Γ (query 23 24 26) := Alpha.convert (Seq.top : Seq Γ (en 27 24 26)) (by decide)
  let b := conj (mem 16 23) (op 16 24 26)
  have e : Seq (b::Γ) b := Seq.top
  have f : Seq Γ (iff (mem 16 23) (imp (neg (eq 16 30)) (eq 16 30))) :=
    d.second.second.second.inst 16 (by decide)
  have s : Seq (b::Γ) (op 30 24 26) :=
    eqMove (contract (f.first.weak.mp e.first)) e.second (by decide)
  have t := Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject)))
  have u : Seq Γ (imp (op 30 24 26) (imp row (conj (eq 24 21) (eq 26 22)))) :=
    ((((Seq.mp.liftTree t).inst 24 (by decide)).inst 26 (by decide)).inst 21
      (by decide)).inst 22 (by decide)
  have r := ((u.weak.mp s).mp d.second.second.first.weak).second
  exact (Seq.obtainEx q r (fresh (by decide)) (by decide)).intro.intro.proof

private def singleAt (a : Nat) := conj (en 26 24 a) (all 26 (imp (en 27 24 26) (eq 26 a)))
private def single := all 24 (imp (le 24) (ex 25 (singleAt 25)))

private def functional : Tree (imp data single) := by
  let Γ := [le 24,data]
  have h : Seq Γ (le 24) := Seq.top
  have d : Seq Γ data := Seq.top.weak
  have z : Seq Γ (neg (mem 24 21)) := d.first.inst 24 (by decide)
  have r : Seq Γ (eq 21 24) := by
    apply Seq.raa (Seq.ax (.refl 21))
    exact eqMove (h.mp z).weak (Seq.top : Seq (neg (eq 21 24)::Γ) (neg (eq 21 24))) rfl
  have x : Seq Γ (query 23 24 22) :=
    eqMove r ((Seq.mp.liftTree point).mp d) (by decide)
  have v : Seq Γ (en 26 24 22) := Alpha.convert x (by decide)
  have k : Seq Γ (singleAt 22) :=
    Seq.pair v (Seq.gen 26 ((Seq.mp.liftTree unique).mp d) (fresh (by decide)))
  have e : Seq Γ (ex 25 (singleAt 25)) := by
    apply Seq.deny k.weak
    let n := all 25 (neg (singleAt 25))
    exact (Seq.top : Seq (n::Γ) n).inst 22 (by decide)
  exact (Seq.gen 24 e.intro (fresh (by decide))).intro.proof

private def actualPairs := fromB (B.ArithGraph.pairsOnly (23 : Fin 24) 21).body
private def facts := conj actualPairs (conj single (en 24 21 22))

private def certify : Tree (imp data facts) := by
  have h : Seq [data] data := Seq.top
  have p : Seq [data] actualPairs := Alpha.convert ((Seq.mp.liftTree pairLaw).mp h) (by decide)
  have s := (Seq.mp.liftTree functional).mp h
  have e : Seq [data] (en 24 21 22) := Alpha.convert ((Seq.mp.liftTree point).mp h) (by decide)
  exact (Seq.pair p (Seq.pair s e)).intro.proof

def singletonGraph : Tree (imp (vacuous 21) (imp (natAt 22) (ex 23 facts))) := by
  let Γ := [natAt 22,vacuous 21]
  have a : Seq Γ (ex 30 row) := Seq.mp.liftTree makePair
  have b : Seq (row::Γ) (ex 23 graph) := Seq.mp.liftTree build
  have d : Seq (graph::row::Γ) data := Seq.pair Seq.top.weak.weak.weak
    (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))
  have r : Seq Γ (ex 23 facts) := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx b _ (fresh (by decide)) (by decide)
    exact Seq.witness 23 ((Seq.mp.liftTree certify).mp d)
  exact r.intro.intro.proof

private def chosen (a : Nat) := conj (en 26 21 a) (all 26 (imp (en 27 21 26) (eq 26 a)))

private def shift : Tree (imp (ex 25 (chosen 25)) (ex 31 (chosen 31))) := by
  have x : Seq [ex 25 (chosen 25)] (ex 25 (chosen 25)) := Seq.top
  have y : Seq [ex 25 (chosen 25)] (ex 31 (chosen 31)) := by
    apply Seq.deny _ x.weak
    let Γ := [all 31 (neg (chosen 31)),ex 25 (chosen 25)]
    have e : Seq Γ (all 31 (neg (chosen 31))) := Seq.top
    have w : Seq Γ (neg (chosen 25)) := e.inst 25 (by decide)
    exact Seq.gen 25 w (fresh (by decide))
  exact y.intro.proof

private def same : Tree (imp single (imp (en 26 21 25) (imp (en 24 21 22) (eq 25 22)))) := by
  let Γ := [en 24 21 22,en 26 21 25,single]
  have f : Seq Γ single := Seq.top.weak.weak
  have a : Seq Γ (en 27 21 25) :=
    Alpha.convert (Seq.top.weak : Seq Γ (en 26 21 25)) (by decide)
  have b : Seq Γ (en 27 21 22) :=
    Alpha.convert (Seq.top : Seq Γ (en 24 21 22)) (by decide)
  have d : Seq Γ (imp (le 21) (ex 25 (chosen 25))) := f.inst 21 (by decide)
  have q := (Seq.mp.liftTree shift).mp (d.mp (Seq.intro (Seq.ax (.refl 21))))
  have s : Seq (chosen 31::Γ) (chosen 31) := Seq.top
  have i : Seq (chosen 31::Γ) (imp (en 27 21 25) (eq 25 31)) :=
    s.second.inst 25 (by decide)
  have j : Seq (chosen 31::Γ) (imp (en 27 21 22) (eq 22 31)) :=
    s.second.inst 22 (by decide)
  have u : Seq (chosen 31::Γ) (eq 25 22) := by
    apply Seq.raa (i.mp a.weak).weak
    exact eqMove (j.mp b.weak).weak
      (Seq.top : Seq (neg (eq 25 22)::chosen 31::Γ) (neg (eq 25 22))) rfl
  exact (Seq.obtainEx q u (fresh (by decide)) (by decide)).intro.intro.intro.proof

/-! One proof of the base case, polymorphic in the entire last step.
The clause for a successor has an empty guard, even when that clause
contains nested arithmetic recursions. -/

private def seed (p : Formula) (i a : Nat) :=
  conj (vacuous i) (conj (en 26 i a) p)
private def initialAt (p : Formula) := ex 24 (ex 25 (seed p 24 25))
private def steps (s : Formula) := all 24 (imp (mem 24 21) (all 25 (imp (succAt 24 25)
  (all 26 (imp (en 27 24 26) (all 27 (imp (en 28 25 27) s)))))))
private def clauses (p s : Formula) := conj actualPairs (conj single
  (conj (initialAt p) (conj (steps s) (en 24 21 22))))
private def xNat := fromB (B.ArithGraph.natural (20 : Fin 23)).body
private def yNat := fromB (B.ArithGraph.natural (21 : Fin 23)).body
private def graphAt (p s : Formula) := conj xNat (conj yNat (ex 23 (clauses p s)))
private def out (p : Formula) := p.change 25 22

private structure Names (p : Formula) : Prop where
  safe : p.allowed 25 22 = true
  move : (seed p 24 25).allowed 24 21 = true
  same : (seed p 24 25).change 24 21 = seed p 21 25
  clear : (out p).occurs 23 = false
  index : (out p).occurs 24 = false
  value : (out p).occurs 25 = false

private def startAt {p : Formula} (c : Names p) :
    Tree (imp (vacuous 21) (imp (out p) (imp (en 24 21 22) (initialAt p)))) := by
  let Γ := [en 24 21 22,out p,vacuous 21]
  have b : Seq Γ (en 26 21 22) := Alpha.convert (Seq.top : Seq Γ (en 24 21 22)) (by decide)
  have v : Seq Γ (seed (out p) 21 22) := Seq.pair Seq.top.weak.weak (Seq.pair b Seq.top.weak)
  have m : (seed p 21 25).allowed 25 22 = true := by
    change ((vacuous 21).allowed 25 22 && ((en 26 21 25).allowed 25 22 &&
      p.allowed 25 22)) = true
    rw [c.safe]
    decide
  have h : Seq Γ (ex 25 (seed p 21 25)) := by
    apply Seq.deny v.weak
    let t := all 25 (neg (seed p 21 25))
    exact (Seq.top : Seq (t::Γ) t).inst 22 m
  have k : Seq Γ (initialAt p) := by
    apply Seq.deny h.weak
    let t := all 24 (neg (ex 25 (seed p 24 25)))
    have n : Seq (t::Γ) (neg (ex 25 ((seed p 24 25).change 24 21))) :=
      (Seq.top : Seq (t::Γ) t).inst 21 c.move
    rw [c.same] at n
    exact n
  exact k.intro.intro.intro.proof

private def noSteps (s : Formula) : Tree (imp (vacuous 21) (steps s)) := by
  have z : Seq [vacuous 21] (neg (mem 24 21)) :=
    (Seq.top : Seq [vacuous 21] (vacuous 21)).inst 24 (by decide)
  have w : Seq [vacuous 21] (steps s) := by
    apply Seq.gen 24 _ (fresh (by decide))
    exact Seq.intro (Seq.boom Seq.top z.weak)
  exact w.intro.proof

private def pack {p : Formula} (c : Names p) (s : Formula) :
    Tree (imp (vacuous 21) (imp (out p)
      (imp (ex 23 facts) (ex 23 (clauses p s))))) := by
  let Γ := [ex 23 facts,out p,vacuous 21]
  have h : Seq Γ (ex 23 facts) := Seq.top
  have u : Seq Γ (vacuous 21) := Seq.top.weak.weak
  have x : Seq Γ (out p) := Seq.top.weak
  have m := ((Seq.mp.liftTree (startAt c)).mp u).mp x
  have f : Seq (facts::Γ) facts := Seq.top
  have a := m.weak.mp f.second.second
  have b := (Seq.mp.liftTree (noSteps s)).mp u
  have t : Fresh 23 Γ := by
    exact (Fresh.cons (Fresh.cons (show Fresh 23 [vacuous 21] from fresh (by decide))
      c.clear) (by decide))
  have r : Seq Γ (ex 23 (clauses p s)) := by
    apply Seq.obtainEx h _ t rfl
    exact Seq.witness 23 (Seq.pair f.first (Seq.pair f.second.first
      (Seq.pair a (Seq.pair b.weak f.second.second))))
  exact r.intro.intro.intro.proof

private def introZero {p : Formula} (c : Names p) (s : Formula)
    (n : Tree (imp (natAt 20) (imp (out p) (natAt 22)))) :
    Tree (imp (natAt 20) (imp (vacuous 21) (imp (out p) (graphAt p s)))) := by
  let Γ := [out p,vacuous 21,natAt 20]
  have x : Seq Γ (natAt 20) := Seq.top.weak.weak
  have h : Seq Γ (vacuous 21) := Seq.top.weak
  have e : Seq Γ (out p) := Seq.top
  have a := ((Seq.mp.liftTree n).mp x).mp e
  have k : Seq Γ (imp (vacuous 21) (natAt 21)) :=
    (Seq.mp.liftTree Induction.natBase).inst 21 (by decide)
  have b : Seq Γ xNat := Alpha.convert x (by decide)
  have y : Seq Γ yNat := Alpha.convert (k.mp h) (by decide)
  have g := ((Seq.mp.liftTree singletonGraph).mp h).mp a
  have t := (((Seq.mp.liftTree (pack c s)).mp h).mp e).mp g
  have r : Seq Γ (graphAt p s) := Seq.pair b (Seq.pair y t)
  exact r.intro.intro.intro.proof

private def baseValue {p : Formula} (c : Names p) (s : Formula) :
    Tree (imp (vacuous 21) (imp (clauses p s) (out p))) := by
  let Γ := [clauses p s,vacuous 21]
  have d : Seq Γ (clauses p s) := Seq.top
  have h : Seq Γ (vacuous 21) := Seq.top.weak
  have k : Seq Γ (imp (vacuous 24) (imp (vacuous 21) (eq 24 21))) :=
    ((Seq.mp.liftTree (Tree.generalize 8 (Tree.generalize 4 emptyUnique))).inst 24
      (by decide)).inst 21 (by decide)
  let Δ := seed p 24 25::ex 25 (seed p 24 25)::Γ
  have a : Seq Δ (seed p 24 25) := Seq.top
  have i : Seq Δ (en 26 21 25) :=
    eqMove ((k.weak.weak.mp a.first).mp h.weak.weak) a.second.first (by decide)
  have e : Seq Δ (eq 25 22) := (((Seq.mp.liftTree same).mp d.second.first.weak.weak).mp i).mp
    d.second.second.second.second.weak.weak
  have y : Seq Δ (out p) := eqMove e a.second.second c.safe
  have v : Seq Γ (out p) := by
    apply Seq.obtainEx d.second.second.first _ (fresh rfl) c.index
    have t : Seq (ex 25 (seed p 24 25)::Γ) (ex 25 (seed p 24 25)) := Seq.top
    exact Seq.obtainEx t y (fresh rfl) c.value
  exact v.intro.intro.proof

private def elimZero {p : Formula} (c : Names p) (s : Formula) :
    Tree (imp (vacuous 21) (imp (graphAt p s) (out p))) := by
  let Γ := [graphAt p s,vacuous 21]
  have h : Seq Γ (graphAt p s) := Seq.top
  have z : Seq Γ (vacuous 21) := Seq.top.weak
  have a := (Seq.mp.liftTree (baseValue c s)).mp z
  have e : Seq Γ (out p) :=
    Seq.obtainEx h.second.second (a.weak.mp Seq.top) (fresh rfl) c.clear
  exact e.intro.intro.proof

private def evaluate {p : Formula} (c : Names p) (s : Formula)
    (n : Tree (imp (natAt 20) (imp (out p) (natAt 22)))) :
    Tree (imp (natAt 20) (imp (vacuous 21) (iff (graphAt p s) (out p)))) := by
  let Γ := [vacuous 21,natAt 20]
  have x : Seq Γ (natAt 20) := Seq.top.weak
  have y : Seq Γ (vacuous 21) := Seq.top
  exact (Seq.pair ((Seq.mp.liftTree (elimZero c s)).mp y)
    (((Seq.mp.liftTree (introZero c s n)).mp x).mp y)).intro.intro.proof

def addition := fromB (B.ArithGraph.addition (20 : Fin 23) 21 22).body
def multiplication := fromB (B.ArithGraph.multiplication (20 : Fin 23) 21 22).body
def exponentiation := fromB (B.ArithGraph.exponentiation (20 : Fin 23) 21 22).body
def one (v : Nat) := fromB (B.nm 1 v)
private def sum := fromB (B.ArithGraph.addition (26 : Fin 28) 20 27).body
private def product := fromB (B.ArithGraph.multiplication (26 : Fin 28) 20 27).body

private theorem initX : Names (eq 20 25) :=
  ⟨by decide,by decide,rfl,by decide,by decide,by decide⟩

private def inputNat : Tree (imp (natAt 20) (imp (eq 20 22) (natAt 22))) := by
  let Γ := [eq 20 22,natAt 20]
  have x : Seq Γ (natAt 20) := Seq.top.weak
  have e : Seq Γ (eq 20 22) := Seq.top
  have a : Seq Γ (natAt 22) := ((Seq.ax (.eqChange 20 22 (natAt 20) (by decide))).mp e).mp x
  exact a.intro.intro.proof

private theorem initZero : Names (vacuous 25) :=
  ⟨by decide,by decide,rfl,by decide,by decide,by decide⟩

private def emptyNat : Tree (imp (natAt 20) (imp (vacuous 22) (natAt 22))) := by
  have t : Seq [natAt 20] (imp (vacuous 22) (natAt 22)) :=
    (Seq.mp.liftTree Induction.natBase).inst 22 (by decide)
  exact t.intro.proof

private theorem initOne : Names (one 25) :=
  ⟨by decide,by decide,rfl,by decide,by decide,by decide⟩

private def oneNat : Tree (imp (natAt 20) (imp (one 22) (natAt 22))) := by
  let Γ := [one 22,natAt 20]
  have v : Seq Γ (neg (all 0 (imp (vacuous 0) (neg (succAt 0 22))))) := Seq.top
  have z : Seq Γ (imp (vacuous 0) (natAt 0)) :=
    (Seq.mp.liftTree Induction.natBase).inst 0 (by decide)
  have a : Seq Γ (imp (natAt 0) (all 5 (imp (succAt 0 5) (natAt 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 0 (by decide)
  have u : Seq Γ (natAt 22) := by
    apply Seq.raa _ v.weak
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.intro
    let Δ := vacuous 0::neg (natAt 22)::Γ
    have d : Seq Δ (imp (succAt 0 22) (natAt 22)) :=
      (a.weak.weak.mp (z.weak.weak.mp Seq.top)).inst 22 (by decide)
    exact Seq.deny (d.weak.mp Seq.top) Seq.top.weak.weak
  exact u.intro.intro.proof

def addZero : Tree (imp (natAt 20) (imp (vacuous 21) (iff addition (eq 20 22)))) :=
  evaluate initX (succAt 26 27) inputNat

def mulZero : Tree (imp (natAt 20) (imp (vacuous 21) (iff multiplication (vacuous 22)))) :=
  evaluate initZero sum emptyNat

def powZero : Tree (imp (natAt 20) (imp (vacuous 21) (iff exponentiation (one 22)))) :=
  evaluate initOne product oneNat

/-! Every accepted computation has a natural endpoint.
Use the genuine-pairs condition on its last entry. No induction on
the operation and no totality assumption for other input tuples is needed. -/

private def last := conj (mem 24 23) (op 24 21 22)
private def endArgs := [en 24 21 22,actualPairs]
private def readEnd := pairItem 25 26::ex 26 (pairItem 25 26)::last::endArgs

private def typedCell : Seq readEnd (natAt 22) := by
  have d : Seq readEnd (pairItem 25 26) := Seq.top
  have w : Seq readEnd last := Seq.top.weak.weak
  have t := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have k : Seq readEnd (imp (op 24 25 26)
      (imp (op 24 21 22) (conj (eq 25 21) (eq 26 22)))) :=
    (((((Seq.mp.liftTree t).inst 24 (by decide)).inst 25 (by decide)).inst 26
      (by decide)).inst 21 (by decide)).inst 22 (by decide)
  have e := ((k.mp d.second.second).mp w.second).second
  exact ((Seq.ax (.eqChange 26 22 (natAt 26) (by decide))).mp e).mp d.second.first

private def endpoint : Tree (imp actualPairs (imp (en 24 21 22) (natAt 22))) := by
  have e : Seq endArgs (ex 24 last) :=
    Alpha.convert (Seq.top : Seq endArgs (en 24 21 22)) (by decide)
  have d : Seq endArgs pairs :=
    Alpha.convert (Seq.top.weak : Seq endArgs actualPairs) (by decide)
  have u : Seq (last::endArgs) last := Seq.top
  have h := d.spec.weak.mp u.first
  have x : Seq endArgs (natAt 22) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx Seq.top typedCell (fresh (by decide)) (by decide)
  exact x.intro.intro.proof

private def outputNat (p s : Formula) : Tree (imp (graphAt p s) (natAt 22)) := by
  let Γ := [graphAt p s]
  have d : Seq Γ (graphAt p s) := Seq.top
  have w : Seq (clauses p s::Γ) (clauses p s) := Seq.top
  have h := ((Seq.mp.liftTree endpoint).mp w.first).mp w.second.second.second.second
  have r : Seq Γ (natAt 22) :=
    Seq.obtainEx d.second.second h (fresh rfl) (by decide)
  exact r.intro.proof

def addNat : Tree (imp addition (natAt 22)) := outputNat (eq 20 25) (succAt 26 27)
def mulNat : Tree (imp multiplication (natAt 22)) := outputNat (vacuous 25) sum
def powNat : Tree (imp exponentiation (natAt 22)) := outputNat (one 25) product

/-! The last transition is forced at every predecessor of a nonempty
right operand, even if the transition is itself another arithmetic graph.
The earlier value comes from totalSingle on that very graph. -/

private def beforeLast : Tree (imp single (imp (mem 24 21) (ex 26 (en 27 24 26)))) := by
  let Γ := [mem 24 21,single]
  have d : Seq Γ single := Seq.top.weak
  have t : Seq Γ (mem 24 21) := Seq.top
  have a : Seq Γ (le 24) := Seq.intro (Seq.boom t.weak Seq.top)
  have b : Seq (singleAt 25::Γ) (singleAt 25) := Seq.top
  have w : Seq (singleAt 25::Γ) (en 27 24 25) := Alpha.convert b.first (by decide)
  have h : Seq Γ (ex 26 (en 27 24 26)) := by
    apply Seq.obtainEx (d.spec.mp a) _ (fresh (by decide)) (by decide)
    apply Seq.deny w.weak
    let n := all 26 (neg (en 27 24 26))
    exact (Seq.top : Seq (n::singleAt 25::Γ) n).inst 25 (by decide)
  exact h.intro.intro.proof

private def predecessor : Tree (imp (succAt 24 21) (mem 24 21)) := by
  have h : Seq [succAt 24 21] (succAt 24 21) := Seq.top
  have b : Seq [succAt 24 21] (iff (mem 24 21) (imp (neg (mem 24 24)) (eq 24 24))) :=
    h.inst 24 (by decide)
  exact (b.second.mp (Seq.intro (Seq.ax (.refl 24)))).intro.proof

private structure EndSlots (s t : Formula) : Prop where
  left : s.allowed 25 21 = true
  right : (s.change 25 21).allowed 27 22 = true
  lands : (s.change 25 21).change 27 22 = t
  safe : t.occurs 23 = false

private def prev (t : Formula) := all 24 (imp (succAt 24 21) (ex 26 t))

private def tailRule {s t : Formula} (n : EndSlots s t) :
    Tree (imp single (imp (steps s) (imp (en 24 21 22) (prev t)))) := by
  let Γ := [succAt 24 21,en 24 21 22,steps s,single]
  have l : Seq Γ (en 24 21 22) := Seq.top.weak
  have h : Seq Γ (steps s) := Seq.top.weak.weak
  have f : Seq Γ single := Seq.top.weak.weak.weak
  have u : Seq Γ (succAt 24 21) := Seq.top
  have e : Seq Γ (en 28 21 22) := Alpha.convert l (by decide)
  have m := (Seq.mp.liftTree predecessor).mp u
  have d := ((Seq.mp.liftTree beforeLast).mp f).mp m
  have b : Seq Γ (imp (succAt 24 21) (all 26 (imp (en 27 24 26)
      (all 27 (imp (en 28 21 27) (s.change 25 21)))))) :=
    (h.spec.mp m).inst 21 n.left
  let Δ := en 27 24 26::Γ
  have k : Seq Δ (imp (en 28 21 22) ((s.change 25 21).change 27 22)) :=
    ((b.mp u).spec.weak.mp Seq.top).inst 22 n.right
  have v := k.mp e.weak
  rw [n.lands] at v
  have a : Seq Γ (ex 26 t) := Seq.obtainEx d (Seq.witness 26 v) (fresh rfl) rfl
  exact (Seq.gen 24 a.intro (fresh rfl)).intro.intro.intro.proof

private def previous {s t : Formula} (n : EndSlots s t) (p : Formula) :
    Tree (imp (graphAt p s) (prev t)) := by
  let Γ := [graphAt p s]
  have h : Seq Γ (graphAt p s) := Seq.top
  have a : Seq (clauses p s::Γ) (clauses p s) := Seq.top
  have y := (((Seq.mp.liftTree (tailRule n)).mp a.second.first).mp
    a.second.second.second.first).mp a.second.second.second.second
  have b : Seq Γ (prev t) :=
    Seq.obtainEx h.second.second y (fresh rfl) (by
      change ((24 != (23 : Nat)) && ((succAt 24 21).occurs 23 ||
        ((26 != (23 : Nat)) && t.occurs 23))) = false
      rw [n.safe]
      decide)
  exact b.intro.proof

def previousSum := fromB (B.ArithGraph.addition (26 : Fin 28) 20 22).body
def previousProduct := fromB (B.ArithGraph.multiplication (26 : Fin 28) 20 22).body

private theorem plusSlots : EndSlots (succAt 26 27) (succAt 26 22) :=
  ⟨by decide,by decide,rfl,by decide⟩
private theorem timesSlots : EndSlots sum previousSum :=
  ⟨by decide,by decide,rfl,by decide⟩
private theorem powerSlots : EndSlots product previousProduct :=
  ⟨by decide,by decide,rfl,by decide⟩

def addLast : Tree (imp addition (all 24 (imp (succAt 24 21) (ex 26 (succAt 26 22))))) :=
  previous plusSlots (eq 20 25)
def mulLast : Tree (imp multiplication (all 24 (imp (succAt 24 21) (ex 26 previousSum)))) :=
  previous timesSlots (vacuous 25)
def powLast : Tree (imp exponentiation (all 24 (imp (succAt 24 21) (ex 26 previousProduct)))) :=
  previous powerSlots (one 25)

end LTF.C.Hilbert.Readout.Arithmetic
