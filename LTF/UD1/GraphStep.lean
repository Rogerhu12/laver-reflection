import LTF.UD1.PowerStep

/-! A single extension of an addition or multiplication graph,
with the indicated next accumulator. The history and the fresh
ordered pair are local witnesses in the original Hilbert language. -/
set_option maxRecDepth 8192

namespace LTF.UD1.GraphStep
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh Kind record advance)
open Radix (add mul)

def castSeq {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d

private def old (k : Kind) := conj (N 140) (conj (N 4) (ex 130 (record k 130 4 139)))
private def input (k : Kind) := conj (succAt 4 5) (conj (old k)
  (conj (N 142) (advance k 139 142)))

private def extend (k : Kind) : Rule (input k) (Iteration.graph k 5 142) := by
  have h : Seq [input k] (input k) := Seq.top
  have s := h.second.first.second
  have a : Seq [input k] (ex 160 (Iteration.extension 5)) :=
    (Seq.mp.liftTree Iteration.appendOne).inst 5 (by decide +kernel)
  have e : Seq [input k] (ex 160 (record k 160 5 142)) := by
    apply Seq.obtainEx s.second _ (fresh (by cases k <;> decide +kernel)) (by cases k <;> decide +kernel)
    apply Seq.obtainEx a.weak _ (fresh (by cases k <;> decide +kernel)) (by cases k <;> decide +kernel)
    let Γ := [Iteration.extension 5,record k 130 4 139,input k]
    have p : Seq Γ (record k 130 4 139) := Seq.top.weak
    have r : Seq Γ (input k) := Seq.top.weak.weak
    have v : Seq Γ Iteration.pre := Seq.pair Seq.top (Seq.pair r.first
      (Seq.pair (Seq.pair p.first p.second.first) r.second.second.first))
    have t : Seq Γ (Iteration.ready k) :=
      Seq.pair v (Seq.pair p (Seq.pair s.first.weak.weak r.second.second.second))
    exact Seq.witness 160 ((Seq.mp.liftTree (Iteration.continueRecord k)).mp t)
  have n := ((Seq.mp.liftTree Iteration.succNat).spec.mp s.first).spec.mp h.first
  exact (Seq.pair h.second.first.first (Seq.pair n e)).intro.proof

private def fromRaw {x y : Formula} (k : Kind) (a : Rule x (old k))
    (b : Rule y (advance k 139 142)) :
    Rule (conj (succAt 4 5) (conj x (conj (N 142) y))) (Iteration.graph k 5 142) := by
  let H := conj (succAt 4 5) (conj x (conj (N 142) y))
  have h : Seq [H] H := Seq.top
  have u := (Seq.mp.liftTree a).mp h.second.first
  have v := (Seq.mp.liftTree b).mp h.second.second.second
  have r := Seq.pair h.first (Seq.pair u (Seq.pair h.second.second.first v))
  exact ((Seq.mp.liftTree (extend k)).mp r).intro.proof

private def addIn : Rule (add 140 4 139) (old .add) := Alpha.sound 200 _ _ (by decide +kernel)
private def addOut : Rule (Iteration.graph .add 5 142) (add 140 5 142) :=
  Alpha.sound 200 _ _ (by decide +kernel)
private def mulIn : Rule (mul 140 4 139) (old .mul) := Alpha.sound 200 _ _ (by decide +kernel)
private def mulOut : Rule (Iteration.graph .mul 5 142) (mul 140 5 142) :=
  Alpha.sound 200 _ _ (by decide +kernel)
private def inner : Rule (add 139 140 142) (advance .mul 139 142) :=
  Alpha.sound 200 _ _ (by decide +kernel)

def addStep : Rule (conj (succAt 4 5) (conj (add 140 4 139)
    (conj (N 142) (succAt 139 142)))) (add 140 5 142) :=
  cut (fromRaw .add addIn (Seq.self (Γ := []) (succAt 139 142)).proof) addOut

def mulStep : Rule (conj (succAt 4 5) (conj (mul 140 4 139)
    (conj (N 142) (add 139 140 142)))) (mul 140 5 142) :=
  cut (fromRaw .mul mulIn inner) mulOut

#print axioms addStep
#print axioms mulStep
end LTF.UD1.GraphStep
