import LTF.UD1.AddAdvance
import LTF.UD1.AddAssoc
import LTF.UD1.MulAdvance

/-! Local graph rules for the distributive law. The running values are
u=y+n, v=x*n and w=z+v. The latter is also x*u, where z=x*y. -/
set_option maxRecDepth 8192

namespace LTF.UD1.MulDistrib
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Iteration (N fresh give)
open Radix (add mul)
open GraphStep (castSeq)

def start := conj (N 130) (conj (N 131) (conj (N 132) (mul 130 131 132)))
def args (n u v w : Fin 160) := conj (mul 130 n v) (conj (add 131 n u) (add 132 v w))
def result (n : Fin 160) := all 133 (all 134 (all 135
  (imp (args n 133 134 135) (mul 130 133 135))))

def check0 : Tree (AddOutput.check 131 4 131 133) := by
  have h : Seq [] (AddOutput.check 131 4 131 133) :=
    castSeq (((((Seq.mp.liftTree (AddOutput.derive.mp LTF.UD1.addition)).inst 131 (by decide +kernel)).inst 4 (by decide +kernel)).inst 131 (by decide +kernel)).inst 133 (by decide +kernel)) (by decide +kernel)
  exact h.proof

def check1 : Tree (IterProduct.check 130 4 4 134) := by
  have h : Seq [] (IterProduct.check 130 4 4 134) :=
    castSeq (((((Seq.mp.liftTree IterProduct.allOutputs).inst 130 (by decide +kernel)).inst 4 (by decide +kernel)).inst 4 (by decide +kernel)).inst 134 (by decide +kernel)) (by decide +kernel)
  exact h.proof

def check2 : Tree (AddOutput.check 132 134 132 135) := by
  have h : Seq [] (AddOutput.check 132 134 132 135) :=
    castSeq (((((Seq.mp.liftTree (AddOutput.derive.mp LTF.UD1.addition)).inst 132 (by decide +kernel)).inst 134 (by decide +kernel)).inst 132 (by decide +kernel)).inst 135 (by decide +kernel)) (by decide +kernel)
  exact h.proof

def check3 : Tree (AddOutput.check 132 134 135 135) := by
  have h : Seq [] (AddOutput.check 132 134 135 135) :=
    castSeq (((((Seq.mp.liftTree (AddOutput.derive.mp LTF.UD1.addition)).inst 132 (by decide +kernel)).inst 134 (by decide +kernel)).inst 135 (by decide +kernel)).inst 135 (by decide +kernel)) (by decide +kernel)
  exact h.proof

def check4 : Tree (IterProduct.check 130 131 132 132) := by
  have h : Seq [] (IterProduct.check 130 131 132 132) :=
    castSeq (((((Seq.mp.liftTree IterProduct.allOutputs).inst 130 (by decide +kernel)).inst 131 (by decide +kernel)).inst 132 (by decide +kernel)).inst 132 (by decide +kernel)) (by decide +kernel)
  exact h.proof

private def inputs := conj (succAt 4 5) (conj (args 4 136 137 138) (args 5 133 134 135))
private def follow : Rule inputs (succAt 136 133) := by
  have z := AddAdvance.step.mp LTF.UD1.addition
  have h : Seq [inputs] inputs := Seq.top
  have t : Seq [inputs] (imp (conj (add 131 4 136) (conj (succAt 4 5) (add 131 5 133)))
      (succAt 136 133)) :=
    castSeq ((((((Seq.mp.liftTree z).inst 131 (by decide +kernel)).inst 4 (by decide +kernel)).inst 136 (by decide +kernel)).inst 5 (by decide +kernel)).inst 133 (by decide +kernel)) (by decide +kernel)
  exact (t.mp (Seq.pair h.second.first.second.first
    (Seq.pair h.first h.second.second.second.first))).intro.proof

private def bump : Rule inputs (add 137 130 134) := by
  have h : Seq [inputs] inputs := Seq.top
  have t : Seq [inputs] (imp (conj (mul 130 4 137) (conj (succAt 4 5) (mul 130 5 134)))
      (add 137 130 134)) :=
    castSeq ((((((Seq.mp.liftTree MulAdvance.step).inst 130 (by decide +kernel)).inst 4 (by decide +kernel)).inst 137 (by decide +kernel)).inst 5 (by decide +kernel)).inst 134 (by decide +kernel)) (by decide +kernel)
  exact (t.mp (Seq.pair h.second.first.first (Seq.pair h.first h.second.second.first))).intro.proof

private def join : Rule inputs (add 138 130 135) := by
  have z := AddAssoc.associate.mp LTF.UD1.addition
  have h : Seq [inputs] inputs := Seq.top
  have t : Seq [inputs] (imp (conj (add 132 137 138)
      (conj (add 137 130 134) (add 132 134 135))) (add 138 130 135)) :=
    castSeq (((((((Seq.mp.liftTree z).inst 132 (by decide +kernel)).inst 137 (by decide +kernel)).inst 130 (by decide +kernel)).inst 138 (by decide +kernel)).inst 134 (by decide +kernel)).inst 135 (by decide +kernel)) (by decide +kernel)
  exact (t.mp (Seq.pair h.second.first.second.second
    (Seq.pair ((Seq.mp.liftTree bump).mp h) h.second.second.second.second))).intro.proof

private def grow : Rule (conj (succAt 136 133) (conj (mul 130 136 138)
    (conj (N 135) (add 138 130 135)))) (mul 130 133 135) := by
  have g := Tree.generalize 140 (Tree.generalize 4 (Tree.generalize 5
    (Tree.generalize 139 (Tree.generalize 142 GraphStep.mulStep))))
  have t : Seq [] (imp (conj (succAt 136 133) (conj (mul 130 136 138)
      (conj (N 135) (add 138 130 135)))) (mul 130 133 135)) :=
    castSeq ((((((Seq.mp.liftTree g).inst 130 (by decide +kernel)).inst 136 (by decide +kernel)).inst 133 (by decide +kernel)).inst 138 (by decide +kernel)).inst 135 (by decide +kernel)) (by decide +kernel)
  exact t.proof

def nextPoint : Rule inputs (imp (mul 130 136 138) (mul 130 133 135)) := by
  have h : Seq [mul 130 136 138,inputs] inputs := Seq.top.weak
  have n := ((Seq.mp.liftTree check3).mp h.second.second.second.second).first
  have s := (Seq.mp.liftTree follow).mp h
  have a := (Seq.mp.liftTree join).mp h
  exact ((Seq.mp.liftTree grow).mp (Seq.pair s
    (Seq.pair Seq.top (Seq.pair n a)))).intro.intro.proof

#print axioms nextPoint
end LTF.UD1.MulDistrib
