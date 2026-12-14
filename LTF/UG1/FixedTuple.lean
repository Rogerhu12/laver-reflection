import LTF.UG1.LimitLanguage
import LTF.UG1.RelBound
import LTF.C.Tuple

/-! Constant assignments and single-coordinate updates. Separate the graph
from the same set of candidate pairs in both constructions. -/
namespace LTF.UG1.Fixed
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open AtomicClause (maps)
open Ordered (op)
open LTF.UG1.Limit (off updated fresh witnessAt)
open LTF.UG1.Rel.Truth (family cover)

set_option maxRecDepth 8192

def write := all 50 (all 51 (all 52 (all 53 (imp (maps 50 6 51) (imp (mem 52 6)
  (imp (mem 53 51) (ex 40 (conj (updated 52 50 40 51) (query 40 52 53)))))))))
def fill := all 51 (all 53 (imp (mem 53 51) (ex 40 (maps 40 6 51))))

namespace Assign

private def value (b : Bool) (i y : Nat) :=
  if b then conj (imp (eq i 52) (eq 53 y)) (imp (neg (eq i 52)) (query 50 i y))
  else eq 53 y
private def cell (b : Bool) (i y : Nat) := conj (mem i 6) (conj (mem y 51) (value b i y))
private def pairAt (b : Bool) (w i y : Nat) := conj (op w i y) (cell b i y)
private def matrix (b : Bool) (w : Nat) := ex 31 (ex 32 (pairAt b w 31 32))
private def codeAt (b : Bool) := all 36 (iff (mem 36 40) (conj (mem 36 65) (matrix b 36)))
private def reads (b : Bool) := all 36 (all 37 (iff (query 40 36 37) (cell b 36 37)))
private def existsCell (b : Bool) (i : Nat) := ex 37 (conj (cell b i 37)
  (all 38 (imp (cell b i 38) (eq 37 38))))
private def law (b : Bool) := all 36 (imp (mem 36 6) (existsCell b 36))
private def fullGraph (b : Bool) := conj (maps 40 6 51) (reads b)

private def separate (b : Bool) : Tree (ex 40 (codeAt b)) := by
  let p := matrix b 0
  have d := Tree.generalize p.domain (separationAt (Γ := []) p).proof
  have a : Seq [] ((ex p.subset p.defining).change p.domain 65) :=
    (Seq.mp.liftTree d).inst 65 (by cases b <;> decide +kernel)
  exact (Limit.fastRename a (q := ex 40 (codeAt b)) (by cases b <;> decide +kernel)).proof

private def inject : Tree (imp (op 16 31 32) (imp (op 16 36 37)
    (conj (eq 31 36) (eq 32 37)))) := by
  have t := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))
  have d : Seq [] (imp (op 16 31 32) (imp (op 16 36 37) (conj (eq 31 36) (eq 32 37)))) :=
    (((Seq.mp.liftTree t).inst 16 (by decide +kernel)).inst 36 (by decide +kernel)).inst 37 (by decide +kernel)
  exact d.proof

private def readCell (b : Bool) : Tree (imp (codeAt b) (imp (query 40 36 37)
    (cell b 36 37))) := by
  let Γ := [query 40 36 37,codeAt b]
  have c : Seq Γ (codeAt b) := Seq.top.weak
  have t : Seq Γ (iff (mem 16 40) (conj (mem 16 65) (matrix b 16))) := by
    cases b <;> exact c.inst 16 (by decide +kernel)
  have d : Seq Γ (cell b 36 37) := by
    apply Seq.obtainEx Seq.top _ (fresh (by cases b <;> decide +kernel)) (by cases b <;> decide +kernel)
    let Δ := conj (mem 16 40) (op 16 36 37)::Γ
    have h : Seq Δ (conj (mem 16 40) (op 16 36 37)) := Seq.top
    apply Seq.obtainEx (t.first.weak.mp h.first).second _ (fresh (by cases b <;> decide +kernel))
      (by cases b <;> decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by cases b <;> decide +kernel)) (by cases b <;> decide +kernel)
    let Ω := pairAt b 16 31 32::ex 32 (pairAt b 16 31 32)::Δ
    have p : Seq Ω (pairAt b 16 31 32) := Seq.top
    have e := ((Seq.mp.liftTree inject).mp p.first).mp h.second.weak.weak
    have u : Seq Ω (cell b 36 32) := by cases b <;> exact eqMove e.first p.second (by decide +kernel)
    cases b <;> exact eqMove e.second u (by decide +kernel)
  exact d.intro.intro.proof

private def makeCell (b : Bool) : Tree (imp (family 6 51 65) (imp (codeAt b)
    (imp (cell b 36 37) (query 40 36 37)))) := by
  let Γ := [cell b 36 37,codeAt b,family 6 51 65]
  have h : Seq Γ (cell b 36 37) := Seq.top
  have c : Seq Γ (codeAt b) := Seq.top.weak
  have a : Seq Γ (family 6 51 65) := Seq.top.weak.weak
  have t : Seq Γ (iff (mem 30 40) (conj (mem 30 65) (matrix b 30))) := by
    cases b <;> exact c.inst 30 (by decide +kernel)
  have z : Seq Γ (ex 30 (op 30 36 37)) :=
    ((Seq.mp.liftTree (Tree.generalize 31 (Tree.generalize 32 SlotPair.pair))).inst 36
      (by decide +kernel)).inst 37 (by decide +kernel)
  have r : Seq Γ (imp (conj (mem 36 6) (conj (mem 37 51) (op 30 36 37))) (mem 30 65)) :=
    ((a.inst 30 (by decide +kernel)).inst 36 (by decide +kernel)).inst 37 (by decide +kernel)
  have d : Seq Γ (query 40 36 37) := by
    apply Seq.obtainEx z _ (fresh (by cases b <;> decide +kernel)) (by decide +kernel)
    let Δ := op 30 36 37::Γ
    have m : Seq Δ (mem 30 65) := r.weak.mp
      (Seq.pair h.first.weak (Seq.pair h.second.first.weak Seq.top))
    have p : Seq Δ (pairAt b 30 36 37) := Seq.pair Seq.top h.weak
    have q : Seq Δ (ex 32 (pairAt b 30 36 32)) := by
      cases b <;> exact witnessAt 37 p (by decide +kernel)
    have v : Seq Δ (matrix b 30) := by cases b <;> exact witnessAt 36 q (by decide +kernel)
    exact witnessAt 30 (Seq.pair (t.second.weak.mp (Seq.pair m v)) Seq.top) (by decide +kernel)
  exact d.intro.intro.intro.proof

private def clean := all 36 (imp (mem 36 40)
  (ex 37 (ex 38 (conj (mem 37 6) (op 36 37 38)))))
private def rangeBound := all 36 (all 37 (imp (query 40 36 37) (mem 37 51)))

private def shape (b : Bool) : Tree (imp (codeAt b) clean) := by
  let Γ := [mem 36 40,codeAt b]
  have c : Seq Γ (codeAt b) := Seq.top.weak
  have d : Seq Γ (ex 37 (ex 38 (conj (mem 37 6) (op 36 37 38)))) := by
    apply Seq.obtainEx (c.spec.first.mp Seq.top).second _ (fresh (by cases b <;> decide +kernel))
      (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by cases b <;> decide +kernel)) (by decide +kernel)
    let Δ := pairAt b 36 31 32::ex 32 (pairAt b 36 31 32)::Γ
    have p : Seq Δ (pairAt b 36 31 32) := Seq.top
    have v : Seq Δ (ex 38 (conj (mem 31 6) (op 36 31 38))) :=
      witnessAt 32 (Seq.pair p.second.first p.first) (by decide +kernel)
    exact witnessAt 31 v (by decide +kernel)
  exact (Seq.gen 36 d.intro (fresh (by cases b <;> decide +kernel))).intro.proof

private def graph (b : Bool) : Tree (imp (law b) (imp (family 6 51 65)
    (imp (codeAt b) (fullGraph b)))) := by
  let Γ := [codeAt b,family 6 51 65,law b]
  have c : Seq Γ (codeAt b) := Seq.top
  have l : Seq Γ (law b) := Seq.top.weak.weak
  have e := Seq.pair ((Seq.mp.liftTree (readCell b)).mp c)
    (((Seq.mp.liftTree (makeCell b)).mp Seq.top.weak).mp c)
  have r : Seq Γ (reads b) := Seq.gen 36 (Seq.gen 37 e (fresh (by cases b <;> decide +kernel)))
    (fresh (by cases b <;> decide +kernel))
  have f : Seq Γ rangeBound := by
    apply Seq.gen 36 _ (fresh (by cases b <;> decide +kernel))
    apply Seq.gen 37 _ (fresh (by cases b <;> decide +kernel))
    exact Seq.intro (e.first.weak.mp Seq.top).second.first
  have u : Seq Γ (Coordinate.total 40 6) := by
    apply Seq.gen 36 _ (fresh (by cases b <;> decide +kernel))
    apply Seq.intro
    apply Seq.obtainEx (l.spec.weak.mp Seq.top) _ (fresh (by cases b <;> decide +kernel)) (by decide +kernel)
    let p := conj (cell b 36 37) (all 38 (imp (cell b 36 38) (eq 37 38)))
    have x : Seq (p::mem 36 6::Γ) p := Seq.top
    have z : Seq Γ (iff (query 40 36 38) (cell b 36 38)) := by
      cases b <;> exact r.spec.inst 38 (by decide +kernel)
    apply Seq.witness 37
    apply Seq.pair (e.second.weak.weak.mp x.first)
    apply Seq.gen 38 _ (fresh (by cases b <;> decide +kernel))
    exact Seq.intro (x.second.spec.weak.mp (z.first.weak.weak.weak.mp Seq.top))
  have a := (Seq.mp.liftTree (shape b)).mp c
  have m : Seq Γ (maps 40 6 51) := Seq.pair (Seq.pair a u) f
  exact (Seq.pair m r).intro.intro.intro.proof

private def build (b : Bool) : Rule (law b) (ex 40 (fullGraph b)) := by
  have h : Seq [law b] (ex 65 (family 6 51 65)) :=
    ((Seq.mp.liftTree cover).inst 6 (by decide +kernel)).inst 51 (by decide +kernel)
  have d : Seq [law b] (ex 40 (fullGraph b)) := by
    apply Seq.obtainEx h _ (fresh (by cases b <;> decide +kernel)) (by cases b <;> decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree (separate b)) _ (fresh (by cases b <;> decide +kernel))
      (by cases b <;> decide +kernel)
    have l : Seq [codeAt b,family 6 51 65,law b] (law b) := Seq.top.weak.weak
    exact Seq.witness 40 ((((Seq.mp.liftTree (graph b)).mp l).mp Seq.top.weak).mp Seq.top)
  exact d.intro.proof

private def constant : Tree (imp (mem 53 51) (law false)) := by
  let Γ := [mem 36 6,mem 53 51]
  have d : Seq Γ (cell false 36 53) := Seq.pair Seq.top
    (Seq.pair Seq.top.weak (Seq.ax (.refl 53)))
  have u : Seq Γ (all 38 (imp (cell false 36 38) (eq 53 38))) :=
    Seq.gen 38 (Seq.intro Seq.top.second.second) (fresh (by decide +kernel))
  have x : Seq Γ (existsCell false 36) := witnessAt 53 (Seq.pair d u) (by decide +kernel)
  exact (Seq.gen 36 x.intro (fresh (by decide +kernel))).intro.proof

private def old := [mem 36 6,mem 53 51,maps 50 6 51]

private def same : Seq old (imp (eq 36 52) (existsCell true 36)) := by
  let Γ := eq 36 52::old
  have a : Seq Γ (eq 36 52) := Seq.top
  have c : Seq Γ (cell true 36 53) :=
    Seq.pair Seq.top.weak (Seq.pair Seq.top.weak.weak
      (Seq.pair (Seq.intro (Seq.ax (.refl 53))) (Seq.intro (Seq.boom a.weak Seq.top))))
  have u : Seq Γ (all 38 (imp (cell true 36 38) (eq 53 38))) := by
    apply Seq.gen 38 _ (fresh (by decide +kernel))
    have h : Seq (cell true 36 38::Γ) (cell true 36 38) := Seq.top
    exact Seq.intro (h.second.second.first.mp a.weak)
  have d : Seq Γ (existsCell true 36) := witnessAt 53 (Seq.pair c u) (by decide +kernel)
  exact d.intro

private def different : Seq old (imp (neg (eq 36 52)) (existsCell true 36)) := by
  let Γ := neg (eq 36 52)::old
  have n : Seq Γ (neg (eq 36 52)) := Seq.top
  have m : Seq Γ (maps 50 6 51) := Seq.top.weak.weak.weak
  have t : Seq Γ (Coordinate.total 50 6) := m.first.second
  have r : Seq Γ (imp (query 50 36 37) (mem 37 51)) := m.second.spec.spec
  have d : Seq Γ (existsCell true 36) := by
    apply Seq.obtainEx (t.spec.mp Seq.top.weak) _ (fresh (by decide +kernel)) (by decide +kernel)
    let p := conj (query 50 36 37) (all 38 (imp (query 50 36 38) (eq 37 38)))
    have a : Seq (p::Γ) p := Seq.top
    have c : Seq (p::Γ) (cell true 36 37) :=
      Seq.pair Seq.top.weak.weak (Seq.pair (r.weak.mp a.first)
        (Seq.pair (Seq.intro (Seq.boom Seq.top n.weak.weak)) (Seq.intro a.first.weak)))
    apply Seq.witness 37
    apply Seq.pair c
    apply Seq.gen 38 _ (fresh (by decide +kernel))
    have h : Seq (cell true 36 38::p::Γ) (cell true 36 38) := Seq.top
    exact Seq.intro (a.second.spec.weak.mp (h.second.second.second.mp n.weak.weak))
  exact d.intro

private def replacement : Tree (imp (maps 50 6 51) (imp (mem 53 51) (law true))) := by
  have n : Seq (neg (existsCell true 36)::old) (neg (eq 36 52)) :=
    Seq.deny (same.weak.weak.mp Seq.top) Seq.top.weak
  have y : Seq old (existsCell true 36) := Seq.raa (different.weak.mp n) Seq.top
  exact (Seq.gen 36 y.intro (fresh (by decide +kernel))).intro.intro.proof

private def inDomain : Tree (imp (maps 50 6 51) (imp (query 50 36 37) (mem 36 6))) := by
  have t := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34
    (Tree.generalize 31 (Tree.generalize 32 Tuple.domain))))
  have r : Seq [] (imp (maps 50 6 51) (imp (query 50 36 37) (mem 36 6))) :=
    (((((Seq.mp.liftTree t).inst 50 (by decide +kernel)).inst 6 (by decide +kernel)).inst 51
      (by decide +kernel)).inst 36 (by decide +kernel)).inst 37 (by decide +kernel)
  exact r.proof

private def readBack : Tree (imp (maps 50 6 51) (imp (mem 52 6) (imp (mem 53 51)
    (imp (fullGraph true) (conj (updated 52 50 40 51) (query 40 52 53)))))) := by
  let Γ := [fullGraph true,mem 53 51,mem 52 6,maps 50 6 51]
  have h : Seq Γ (fullGraph true) := Seq.top
  have m : Seq Γ (maps 50 6 51) := Seq.top.weak.weak.weak
  have d : Seq Γ (iff (query 40 52 53) (cell true 52 53)) :=
    (h.second.inst 52 (by decide +kernel)).inst 53 (by decide +kernel)
  have a : Seq Γ (cell true 52 53) := Seq.pair Seq.top.weak.weak
    (Seq.pair Seq.top.weak (Seq.pair (Seq.intro (Seq.ax (.refl 53)))
      (Seq.intro (Seq.boom (Seq.ax (.refl 52)) Seq.top))))
  have u : Seq Γ (off 52 50 40) := by
    apply Seq.gen 36 _ (fresh (by decide +kernel))
    apply Seq.gen 37 _ (fresh (by decide +kernel))
    apply Seq.intro
    let p := conj (neg (eq 36 52)) (query 50 36 37)
    have x : Seq (p::Γ) p := Seq.top
    have y := ((Seq.mp.liftTree inDomain).mp m.weak).mp x.second
    have z : Seq (p::Γ) (mem 37 51) := m.second.spec.spec.weak.mp x.second
    exact h.second.spec.spec.second.weak.mp (Seq.pair y (Seq.pair z
      (Seq.pair (Seq.intro (Seq.boom Seq.top x.first.weak)) (Seq.intro x.second.weak))))
  exact (Seq.pair (Seq.pair h.first u) (d.second.mp a)).intro.intro.intro.intro.proof

def writeTree : Tree write := by
  let Γ := [mem 53 51,mem 52 6,maps 50 6 51]
  have m : Seq Γ (maps 50 6 51) := Seq.top.weak.weak
  have l := ((Seq.mp.liftTree replacement).mp m).mp Seq.top
  have f := (((Seq.mp.liftTree readBack).mp m).mp Seq.top.weak).mp Seq.top
  have d : Seq Γ (ex 40 (conj (updated 52 50 40 51) (query 40 52 53))) := by
    apply Seq.obtainEx ((Seq.mp.liftTree (build true)).mp l) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 40 (f.weak.mp Seq.top)
  exact Tree.generalize 50 (Tree.generalize 51 (Tree.generalize 52
    (Tree.generalize 53 d.intro.intro.intro.proof)))

def fillTree : Tree fill := by
  have a : Seq [mem 53 51] (law false) := (Seq.mp.liftTree constant).mp Seq.top
  have d : Seq [mem 53 51] (ex 40 (maps 40 6 51)) := by
    apply Seq.obtainEx ((Seq.mp.liftTree (build false)).mp a) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 40 Seq.top.first
  exact Tree.generalize 51 (Tree.generalize 53 d.intro.proof)

end Assign

def writeProof : Tree write := Assign.writeTree
def fillProof : Tree fill := Assign.fillTree

end LTF.UG1.Fixed
