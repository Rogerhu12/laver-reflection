import LTF.UD1.QuotientEq
import LTF.UD1.MulLower
import LTF.UD1.AddRight
import LTF.UD1.Scale

/-! D08. Recover the strict bound on the updated quotient. Follow
the two products and two sums of its actual decomposition backwards
from membership of the new code in its successor. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Quotient
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh)
open Radix (add mul)
open GraphStep (castSeq)

private def carried (a b c : Nat) := imp (N c)
  (imp (le a b) (imp (mem b c) (mem a c)))

private def carry : Tree (all 140 (all 141 (all 142 (carried 140 141 142)))) := by
  let Γ := [mem 141 142,le 140 141,N 142]
  have n : Seq Γ (N 142) := Seq.top.weak.weak
  have l : Seq Γ (le 140 141) := Seq.top.weak
  have m : Seq Γ (mem 141 142) := Seq.top
  have u : Seq Γ (imp (N 142) (transitive 142)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 142 (by decide +kernel)
  have w : Seq Γ (imp (mem 141 142) (all 2 (imp (mem 2 141) (mem 2 142)))) :=
    (u.mp n).inst 141 (by decide +kernel)
  have k : Seq Γ (imp (mem 140 141) (mem 140 142)) := (w.mp m).inst 140 (by decide +kernel)
  have b : Seq (neg (mem 140 142)::Γ) (neg (mem 140 141)) :=
    Seq.deny (k.weak.weak.mp Seq.top) Seq.top.weak
  have t : Seq (neg (mem 140 142)::Γ) (neg (mem 141 142)) :=
    eqMove (l.weak.mp b) Seq.top rfl
  have r : Seq Γ (mem 140 142) := Seq.raa m.weak t
  exact Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 r.intro.intro.intro.proof))

private def positive : Rule (N 142) (imp (mem 146 142) (pos 142)) := by
  let Γ := [vacuous 157,mem 146 142,N 142]
  have n : Seq Γ (N 142) := Seq.top.weak.weak
  have i : Seq Γ (mem 146 142) := Seq.top.weak
  have z : Seq Γ (vacuous 157) := Seq.top
  have p : Seq Γ (imp (N 142) (down 142)) := (Seq.mp.liftTree membersNatural).inst 142 (by decide +kernel)
  have a : Seq Γ (imp (mem 146 142) (N 146)) := (p.mp n).inst 146 (by decide +kernel)
  have b : Seq Γ (imp (N 146) (OrbitCover.interval 146)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 146 (by decide +kernel)
  have d : Seq Γ (imp (vacuous 157) (le 157 146)) := (b.mp (a.mp i)).first.inst 157 (by decide +kernel)
  have t : Seq Γ (carried 157 146 142) :=
    (((Seq.mp.liftTree carry).inst 157 (by decide +kernel)).inst 146 (by decide +kernel)).spec
  have h := ((t.mp n).mp (d.mp z)).mp i
  have e : Seq [mem 146 142,N 142] (ex 157 (vacuous 157)) := Alpha.convert (Seq.ax .empty) (by decide +kernel)
  exact (Seq.obtainEx e (Seq.witness 157 (Seq.pair z h)) (fresh (by decide +kernel))
    (by decide +kernel)).intro.intro.proof

private def product : Rule (conj (mem 146 140) (mul 140 141 142)) (le 141 142) := by
  let H := conj (mem 146 140) (mul 140 141 142)
  have h : Seq [H] H := Seq.top
  have n : Seq [H] (N 140) := Alpha.convert h.second.first (by decide +kernel)
  have p : Seq [H] (imp (N 140) (imp (mem 146 140) (pos 140))) :=
    (Seq.mp.liftTree (Tree.generalize 142 positive)).inst 140 (by decide +kernel)
  exact ((Seq.mp.liftTree MulLower.derive).mp
    (Seq.pair ((p.mp n).mp h.first) h.second)).intro.proof

private def total : Rule (add 140 141 142) (le 141 142) := by
  let H := add 140 141 142
  let A := OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)
  have h : Seq [H] H := Seq.top
  have v : Seq [H] A := (Seq.mp.liftTree Scale.liftAdd).spec.spec.spec.mp h
  have t : Seq [H] (imp A (AddRight.resultAt 140 141 142)) :=
    castSeq ((((Seq.mp.liftTree (Tree.generalize 140 (Tree.generalize 162
      (Tree.generalize 150 AddRight.derive)))).inst 141 (by decide +kernel)).inst 140
        (by decide +kernel)).inst 142 (by decide +kernel)) (by decide +kernel)
  exact (t.mp v).second.first.intro.proof

private def factors := conj (mem 122 134) (conj (mem 129 131) equation)
private def chain := conj (le 125 132) (conj (le 132 133) (conj (le 133 154) (le 154 137)))

private def first : Rule factors (le 125 132) := by
  have h : Seq [factors] factors := Seq.top
  have g := Tree.generalize 146 (Tree.generalize 140 (Tree.generalize 141
    (Tree.generalize 142 product)))
  have t : Seq [factors] (imp (conj (mem 122 134) (mul 134 125 132)) (le 125 132)) :=
    castSeq (((((Seq.mp.liftTree g).inst 122 (by decide +kernel)).inst 134
      (by decide +kernel)).inst 125 (by decide +kernel)).inst 132 (by decide +kernel)) (by decide +kernel)
  exact (t.mp (Seq.pair h.first h.second.second.first)).intro.proof

private def third : Rule factors (le 133 154) := by
  have h : Seq [factors] factors := Seq.top
  have g := Tree.generalize 146 (Tree.generalize 140 (Tree.generalize 141
    (Tree.generalize 142 product)))
  have t : Seq [factors] (imp (conj (mem 129 131) (mul 131 133 154)) (le 133 154)) :=
    castSeq (((((Seq.mp.liftTree g).inst 129 (by decide +kernel)).inst 131
      (by decide +kernel)).inst 133 (by decide +kernel)).inst 154 (by decide +kernel)) (by decide +kernel)
  exact (t.mp (Seq.pair h.second.first h.second.second.second.second.first)).intro.proof

private def order : Rule factors chain := by
  have h : Seq [factors] factors := Seq.top
  have g := Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 total))
  have p : Seq [factors] (imp (add 122 132 133) (le 132 133)) :=
    castSeq ((((Seq.mp.liftTree g).inst 122 (by decide +kernel)).inst 132
      (by decide +kernel)).inst 133 (by decide +kernel)) (by decide +kernel)
  have q : Seq [factors] (imp (add 129 154 137) (le 154 137)) :=
    castSeq ((((Seq.mp.liftTree g).inst 129 (by decide +kernel)).inst 154
      (by decide +kernel)).inst 137 (by decide +kernel)) (by decide +kernel)
  have a := (Seq.mp.liftTree first).mp h
  have b := (Seq.mp.liftTree third).mp h
  have t := h.second.second.second
  exact (Seq.pair a (Seq.pair (p.mp t.first) (Seq.pair b (q.mp t.second.second)))).intro.proof

def limit : Rule (conj (N 137) (conj (succAt 137 126) factors)) (mem 125 126) := by
  let H := conj (N 137) (conj (succAt 137 126) factors)
  have h : Seq [H] H := Seq.top
  have s := h.second.first
  have t := (Seq.mp.liftTree order).mp h.second.second
  have y : Seq [H] (imp (N 137) (all 5 (imp (succAt 137 5) (N 5)))) :=
    (Seq.mp.liftTree Iteration.succNat).inst 137 (by decide +kernel)
  have w : Seq [H] (imp (succAt 137 126) (N 126)) := (y.mp h.first).inst 126 (by decide +kernel)
  have n := w.mp s
  have z : Seq [H] (iff (mem 137 126) (le 137 137)) := s.inst 137 (by decide +kernel)
  have m := z.second.mp (Seq.intro (Seq.ax (.refl 137)))
  have a : Seq [H] (carried 125 132 126) :=
    (((Seq.mp.liftTree carry).inst 125 (by decide +kernel)).inst 132 (by decide +kernel)).inst 126 (by decide +kernel)
  have b : Seq [H] (carried 132 133 126) :=
    (((Seq.mp.liftTree carry).inst 132 (by decide +kernel)).inst 133 (by decide +kernel)).inst 126 (by decide +kernel)
  have c : Seq [H] (carried 133 154 126) :=
    (((Seq.mp.liftTree carry).inst 133 (by decide +kernel)).inst 154 (by decide +kernel)).inst 126 (by decide +kernel)
  have d : Seq [H] (carried 154 137 126) :=
    (((Seq.mp.liftTree carry).inst 154 (by decide +kernel)).inst 137 (by decide +kernel)).inst 126 (by decide +kernel)
  have k := ((d.mp n).mp t.second.second.second).mp m
  have l := ((c.mp n).mp t.second.second.first).mp k
  have r := ((b.mp n).mp t.second.first).mp l
  exact (((a.mp n).mp t.first).mp r).intro.proof

#print axioms limit
end LTF.UD1.Quotient
