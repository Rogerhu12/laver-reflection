import LTF.C.GeometrySuccessor
import LTF.C.SlotPair
import LTF.C.Growth

namespace LTF.C.Hilbert.C2.Three
open Formula
open LTF

def facts := conj (Statement.inductiveAtZero.change 0 6)
  (conj (mem 20 6) (conj (mem 21 6) (conj (mem 23 6)
    (conj (neg (eq 20 21)) (conj (neg (eq 20 23)) (neg (eq 21 23)))))))

private def ctx := [succAt 23 6,SlotPair.data]
private def complete : Seq ctx facts := by
  have a : Seq ctx SlotPair.data := Seq.top.weak
  have t := a.second.first
  have s : Seq ctx (succAt 23 6) := Seq.top
  have r : Seq ctx (Induction.step Statement.inductiveAtZero) := Seq.mp.liftTree Induction.natStep
  have k : Seq ctx (imp (succAt 23 6) (Statement.inductiveAtZero.change 0 6)) :=
    ((r.inst 23 (by decide)).mp a.first).inst 6 (by decide)
  have x : Seq ctx (iff (mem 20 6) (imp (neg (mem 20 23)) (eq 20 23))) := s.inst 20 (by decide)
  have y : Seq ctx (iff (mem 21 6) (imp (neg (mem 21 23)) (eq 21 23))) := s.inst 21 (by decide)
  have z : Seq ctx (iff (mem 23 6) (imp (neg (mem 23 23)) (eq 23 23))) := s.inst 23 (by decide)
  have u := x.second.mp (Seq.intro (Seq.boom t.first.weak Seq.top))
  have v := y.second.mp (Seq.intro (Seq.boom t.second.first.weak Seq.top))
  have w := z.second.mp (Seq.intro (Seq.ax (.refl 23)))
  have n : Seq ctx (neg (mem 23 23)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 23 (by decide)
  have p : Seq ctx (neg (eq 20 23)) := by
    have e : Seq (eq 20 23::ctx) (eq 20 23) := Seq.top
    exact Seq.deny (eqMove e t.first.weak (by decide)) n.weak
  have q : Seq ctx (neg (eq 21 23)) := by
    have e : Seq (eq 21 23::ctx) (eq 21 23) := Seq.top
    exact Seq.deny (eqMove e t.second.first.weak (by decide)) n.weak
  exact Seq.pair (k.mp s) (Seq.pair u (Seq.pair v (Seq.pair w
    (Seq.pair t.second.second.first (Seq.pair p q)))))

def create : Tree (ex 20 (ex 21 (ex 23 (ex 6 facts)))) := by
  have d : Seq [SlotPair.data] (ex Descent.A (succAt 23 Descent.A)) :=
    (Seq.mp.liftTree (Tree.generalize 90 Geometry.successorAt)).inst 23 (by decide)
  have s : Seq [SlotPair.data] (ex 6 (succAt 23 6)) := Alpha.convert d (by decide)
  have y : Seq [SlotPair.data] (ex 6 facts) := Seq.obtainEx s (Seq.witness 6 complete)
    (by intro p hp; obtain rfl := List.mem_singleton.mp hp; decide) (by decide)
  have t := Seq.witness 20 (Seq.witness 21 (Seq.witness 23 y))
  exact Tree.mp (Height.unpack [20,21,23,22] t (by decide +kernel)).intro.proof SlotPair.construct

#print axioms create
end LTF.C.Hilbert.C2.Three
