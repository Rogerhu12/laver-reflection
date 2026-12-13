/- Adapted for the G14 column construction from LTF/UG3/FourTuple.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.FourVary

namespace LTF.UG2.Column.Three
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open AtomicClause (maps comparison)
set_option maxRecDepth 8192

def pairs := conj (query 5 31 41) (conj (query 5 32 42)
  (conj (query 5 33 43) (query 5 34 44)))
def whereAt := conj (mem 31 3) (conj (mem 32 3) (conj (mem 33 3) (mem 34 3)))
def given := conj (maps 5 3 4) pairs

def inputs : Rule given whereAt := by
  have u := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34
    (Tree.generalize 31 (Tree.generalize 32 Tuple.domain))))
  have v : Seq [given] (all 31 (all 32 (imp (maps 5 3 4)
      (imp (query 5 31 32) (mem 31 3))))) :=
    (((Seq.mp.liftTree u).inst 5 (by decide)).inst 3 (by decide)).inst 4 (by decide)
  have t : Seq [given] (all 60 (all 61 (imp (maps 5 3 4)
      (imp (query 5 60 61) (mem 60 3))))) := alpha v (by decide)
  have h : Seq [given] given := Seq.top
  have x0 : Seq [given] (imp (maps 5 3 4) (imp (query 5 31 41) (mem 31 3))) :=
    (t.inst 31 (by decide)).inst 41 (by decide)
  have m0 := (x0.mp h.first).mp h.second.first
  have x1 : Seq [given] (imp (maps 5 3 4) (imp (query 5 32 42) (mem 32 3))) :=
    (t.inst 32 (by decide)).inst 42 (by decide)
  have m1 := (x1.mp h.first).mp h.second.second.first
  have x2 : Seq [given] (imp (maps 5 3 4) (imp (query 5 33 43) (mem 33 3))) :=
    (t.inst 33 (by decide)).inst 43 (by decide)
  have m2 := (x2.mp h.first).mp h.second.second.second.first
  have x3 : Seq [given] (imp (maps 5 3 4) (imp (query 5 34 44) (mem 34 3))) :=
    (t.inst 34 (by decide)).inst 44 (by decide)
  have m3 := (x3.mp h.first).mp h.second.second.second.second
  exact (Seq.pair m0 (Seq.pair m1 (Seq.pair m2 m3))).intro.proof

def named (b c d : Nat) := ex 10 (conj (maps 10 6 3)
  (conj (query 10 20 31) (conj (query 10 21 b)
    (conj (query 10 23 c) (query 10 24 d)))))

private def initial : Rule (conj Four.axes whereAt) (named 31 31 31) := by
  let p := conj Four.axes whereAt
  let r := conj (maps 45 6 3) (all 37 (imp (mem 37 6) (query 45 37 31)))
  have h : Seq [p] p := Seq.top
  have u := (Seq.mp.liftTree Four.seed).mp h.second.first
  have e : Seq [p] (ex 45 (conj (maps 45 6 3) (conj (query 45 20 31) (conj (query 45 21 31)
      (conj (query 45 23 31) (query 45 24 31)))))) := by
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    have t : Seq [r,p] r := Seq.top
    have x0 : Seq [r,p] (imp (mem 20 6) (query 45 20 31)) := t.second.inst 20 (by decide)
    have m0 := x0.mp h.first.first.weak
    have x1 : Seq [r,p] (imp (mem 21 6) (query 45 21 31)) := t.second.inst 21 (by decide)
    have m1 := x1.mp h.first.second.first.weak
    have x2 : Seq [r,p] (imp (mem 23 6) (query 45 23 31)) := t.second.inst 23 (by decide)
    have m2 := x2.mp h.first.second.second.first.weak
    have x3 : Seq [r,p] (imp (mem 24 6) (query 45 24 31)) := t.second.inst 24 (by decide)
    have m3 := x3.mp h.first.second.second.second.first.weak
    exact Seq.witness 45 (Seq.pair t.first (Seq.pair m0 (Seq.pair m1 (Seq.pair m2 m3))))
  have a : Seq [p] (named 31 31 31) := alpha e (by decide)
  exact a.intro.proof

private def action (i : Nat) := imp Four.axes (imp (ex 10 (env 3 10))
  (imp (mem 56 3) (ex 11 (changed 3 i))))

private def alter (i : Nat) (hi : Name i) :
    Tree (all 32 (all 33 (all 34 (all 56 (action i))))) := by
  let Γ := [mem 56 3,ex 10 (env 3 10),Four.axes]
  have h : Seq Γ Four.axes := Seq.top.weak.weak
  have e : Seq Γ (ex 10 (env 3 10)) := Seq.top.weak
  have m : Seq Γ (mem 56 3) := Seq.top
  have u : Seq Γ (ex 11 (changed 3 i)) := by
    apply Seq.obtainEx e _ (fresh (by decide))
      (by cases (slotCase i hi) <;> decide)
    have t := (Seq.mp.liftTree (vary 3 i (Or.inl rfl) hi)).mp
      (Seq.pair h.weak (Seq.top (p := env 3 10)))
    apply Seq.obtainEx (t.first.spec.mp m.weak) _ (fresh (by decide)) (by simp [ex,occurs])
    exact Seq.witness 11 Seq.top.second
  exact .generalize 32 (.generalize 33 (.generalize 34 (.generalize 56 u.intro.intro.intro.proof)))

def assign : Rule (conj Four.axes whereAt) (ex 10 (env 3 10)) := by
  let p := conj Four.axes whereAt
  have h : Seq [p] p := Seq.top
  have t0 := (Seq.mp.liftTree initial).mp h
  have w32 : Seq [p] (all 32 (all 33 (all 34 (all 56 (action 32))))) :=
    Seq.mp.liftTree (alter 32 (by unfold Name; decide))
  have d32 : Seq [p] (imp Four.axes (imp (named 31 31 31) (imp (mem 32 3)
      (ex 11 (conj (maps 11 6 3) (conj (query 11 20 31) (conj (query 11 21 32)
        (conj (query 11 23 31) (query 11 24 31))))))))) :=
    ((((w32.inst 31 (by decide)).inst 31 (by decide)).inst 31 (by decide)).inst 32 (by decide))
  have t1 : Seq [p] (named 32 31 31) :=
    alpha (((d32.mp h.first).mp t0).mp h.second.second.first) (by decide)
  have w33 : Seq [p] (all 32 (all 33 (all 34 (all 56 (action 33))))) :=
    Seq.mp.liftTree (alter 33 (by unfold Name; decide))
  have d33 : Seq [p] (imp Four.axes (imp (named 32 31 31) (imp (mem 33 3)
      (ex 11 (conj (maps 11 6 3) (conj (query 11 20 31) (conj (query 11 21 32)
        (conj (query 11 23 33) (query 11 24 31))))))))) :=
    ((((w33.inst 32 (by decide)).inst 31 (by decide)).inst 31 (by decide)).inst 33 (by decide))
  have t2 : Seq [p] (named 32 33 31) :=
    alpha (((d33.mp h.first).mp t1).mp h.second.second.second.first) (by decide)
  have w34 : Seq [p] (all 32 (all 33 (all 34 (all 56 (action 34))))) :=
    Seq.mp.liftTree (alter 34 (by unfold Name; decide))
  have d34 : Seq [p] (imp Four.axes (imp (named 32 33 31) (imp (mem 34 3)
      (ex 11 (conj (maps 11 6 3) (conj (query 11 20 31) (conj (query 11 21 32)
        (conj (query 11 23 33) (query 11 24 34))))))))) :=
    ((((w34.inst 32 (by decide)).inst 33 (by decide)).inst 31 (by decide)).inst 34 (by decide))
  have t3 : Seq [p] (named 32 33 34) :=
    alpha (((d34.mp h.first).mp t2).mp h.second.second.second.second) (by decide)
  exact t3.intro.proof

def target := conj (maps 11 6 4) (conj (query 11 20 41)
  (conj (query 11 21 42) (conj (query 11 23 43) (query 11 24 44))))
def movement := conj given (conj Four.axes (conj (env 3 10) comparison))

def move : Rule movement target := by
  have h : Seq [movement] movement := Seq.top
  have a := h.first
  have d := (Seq.mp.liftTree inputs).mp a
  have b := h.second.first
  have c := h.second.second.first
  have e := h.second.second.second
  have t := (((Seq.mp.liftTree Coordinate.coordinate).mp c.first.first.second).mp
    a.first.first.second).mp e.second.first
  have x0 : Seq [movement] (imp (conj (mem 20 6) (conj (mem 31 3)
      (conj (query 10 20 31) (query 5 31 41)))) (query 11 20 41)) :=
    ((t.inst 20 (by decide)).inst 31 (by decide)).inst 41 (by decide)
  have m0 := x0.mp (Seq.pair b.first
    (Seq.pair d.first (Seq.pair c.second.first a.second.first)))
  have x1 : Seq [movement] (imp (conj (mem 21 6) (conj (mem 32 3)
      (conj (query 10 21 32) (query 5 32 42)))) (query 11 21 42)) :=
    ((t.inst 21 (by decide)).inst 32 (by decide)).inst 42 (by decide)
  have m1 := x1.mp (Seq.pair b.second.first
    (Seq.pair d.second.first (Seq.pair c.second.second.first a.second.second.first)))
  have x2 : Seq [movement] (imp (conj (mem 23 6) (conj (mem 33 3)
      (conj (query 10 23 33) (query 5 33 43)))) (query 11 23 43)) :=
    ((t.inst 23 (by decide)).inst 33 (by decide)).inst 43 (by decide)
  have m2 := x2.mp (Seq.pair b.second.second.first
    (Seq.pair d.second.second.first (Seq.pair c.second.second.second.first a.second.second.second.first)))
  have x3 : Seq [movement] (imp (conj (mem 24 6) (conj (mem 34 3)
      (conj (query 10 24 34) (query 5 34 44)))) (query 11 24 44)) :=
    ((t.inst 24 (by decide)).inst 34 (by decide)).inst 44 (by decide)
  have m3 := x3.mp (Seq.pair b.second.second.second.first
    (Seq.pair d.second.second.second (Seq.pair c.second.second.second.second a.second.second.second.second)))
  exact (Seq.pair e.first (Seq.pair m0 (Seq.pair m1 (Seq.pair m2 m3)))).intro.proof

end LTF.UG2.Column.Three
