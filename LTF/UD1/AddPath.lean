import LTF.UD1.ZeroSteps
import LTF.UD1.AddOutput

/-! Coupled induction for association of addition. The running
accumulators for y+n and (x+y)+n advance together. Their connecting
graph x+(y+n) is extended using the same two successor witnesses. -/
set_option maxRecDepth 8192

namespace LTF.UD1.AddAssoc
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh give)
open Radix (add)
open GraphStep (castSeq)

def start := conj (N 141) (conj (N 143) (add 140 141 143))
def line (i u v : Fin 160) := conj (N u) (conj (N v)
  (conj (add 141 i u) (conj (add 140 u v) (add 143 i v))))
def path (i : Fin 160) := ex 146 (ex 147 (line i 146 147))

private def base : Rule start (all 4 (imp (vacuous 4) (path 4))) := by
  let Γ := [vacuous 4,start]
  have h : Seq Γ start := Seq.top.weak
  have z : Seq Γ (vacuous 4) := Seq.top
  have v := Tree.generalize 122 (Tree.generalize 125 Radix.plusEmpty)
  have a : Seq Γ (imp (conj (N 141) (vacuous 4)) (add 141 4 141)) :=
    castSeq (((Seq.mp.liftTree v).inst 141 (by decide +kernel)).inst 4 (by decide +kernel)) (by decide +kernel)
  have b : Seq Γ (imp (conj (N 143) (vacuous 4)) (add 143 4 143)) :=
    castSeq (((Seq.mp.liftTree v).inst 143 (by decide +kernel)).inst 4 (by decide +kernel)) (by decide +kernel)
  have r : Seq Γ (line 4 141 143) := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair (a.mp (Seq.pair h.first z))
      (Seq.pair h.second.second (b.mp (Seq.pair h.second.first z)))))
  have t : Seq Γ (ex 147 (line 4 141 147)) := give 143 r (by decide +kernel) (by decide +kernel)
  have d : Seq Γ (path 4) := give 141 t (by decide +kernel) (by decide +kernel)
  exact (Seq.gen 4 d.intro (fresh (by decide +kernel))).intro.proof

private def rise (x y : Nat) := conj (N y) (succAt x y)
private def choose : Rule (N 146) (ex 148 (rise 146 148)) := by
  have h : Seq [N 146] (N 146) := Seq.top
  have p : Seq [N 146] (imp (N 146) (ex 5 (succAt 146 5))) :=
    (Seq.mp.liftTree Iteration.supply).inst 146 (by decide +kernel)
  have z : Seq [N 146] (ex 148 (succAt 146 148)) := Alpha.convert (p.mp h) (by decide +kernel)
  have n : Seq [N 146] (imp (N 146) (all 5 (imp (succAt 146 5) (N 5)))) :=
    (Seq.mp.liftTree Iteration.succNat).inst 146 (by decide +kernel)
  have t : Seq [N 146] (imp (succAt 146 148) (N 148)) := (n.mp h).inst 148 (by decide +kernel)
  have d : Seq [N 146] (ex 148 (rise 146 148)) := by
    apply Seq.obtainEx z _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 148 (Seq.pair (t.weak.mp Seq.top) Seq.top)
  exact d.intro.proof

private def other : Rule (N 147) (ex 149 (rise 147 149)) := by
  have d : Seq [] (imp (N 147) (ex 149 (rise 147 149))) :=
    Alpha.convert ((Seq.mp.liftTree (Tree.generalize 146 choose)).inst 147
      (by decide +kernel)) (by decide +kernel)
  exact d.proof

private def left : Rule (conj (succAt 4 5) (conj (add 141 4 146) (rise 146 148)))
    (add 141 5 148) := by
  have g := Tree.generalize 140 (Tree.generalize 139 (Tree.generalize 142 GraphStep.addStep))
  have t : Seq [] (imp (conj (succAt 4 5) (conj (add 141 4 146) (rise 146 148)))
      (add 141 5 148)) :=
    castSeq ((((Seq.mp.liftTree g).inst 141 (by decide +kernel)).inst 146
      (by decide +kernel)).inst 148 (by decide +kernel)) (by decide +kernel)
  exact t.proof

private def right : Rule (conj (succAt 4 5) (conj (add 143 4 147) (rise 147 149)))
    (add 143 5 149) := by
  have g := Tree.generalize 140 (Tree.generalize 139 (Tree.generalize 142 GraphStep.addStep))
  have t : Seq [] (imp (conj (succAt 4 5) (conj (add 143 4 147) (rise 147 149)))
      (add 143 5 149)) :=
    castSeq ((((Seq.mp.liftTree g).inst 143 (by decide +kernel)).inst 147
      (by decide +kernel)).inst 149 (by decide +kernel)) (by decide +kernel)
  exact t.proof

private def bridge : Rule (conj (succAt 146 148) (conj (add 140 146 147) (rise 147 149)))
    (add 140 148 149) := by
  have g := Tree.generalize 4 (Tree.generalize 5 (Tree.generalize 139
    (Tree.generalize 142 GraphStep.addStep)))
  have t : Seq [] (imp (conj (succAt 146 148) (conj (add 140 146 147) (rise 147 149)))
      (add 140 148 149)) :=
    castSeq (((((Seq.mp.liftTree g).inst 146 (by decide +kernel)).inst 148
      (by decide +kernel)).inst 147 (by decide +kernel)).inst 149 (by decide +kernel)) (by decide +kernel)
  exact t.proof

private def context := [rise 147 149,rise 146 148,line 4 146 147,succAt 4 5]

private def update : Seq context (path 5) := by
  have p : Seq context (line 4 146 147) := Seq.top.weak.weak
  have s : Seq context (succAt 4 5) := Seq.top.weak.weak.weak
  have u : Seq context (rise 146 148) := Seq.top.weak
  have v : Seq context (rise 147 149) := Seq.top
  have a := (Seq.mp.liftTree left).mp (Seq.pair s (Seq.pair p.second.second.first u))
  have b := (Seq.mp.liftTree right).mp (Seq.pair s (Seq.pair p.second.second.second.second v))
  have c := (Seq.mp.liftTree bridge).mp
    (Seq.pair u.second (Seq.pair p.second.second.second.first v))
  have r : Seq context (line 5 148 149) :=
    Seq.pair u.first (Seq.pair v.first (Seq.pair a (Seq.pair c b)))
  have t : Seq context (ex 147 (line 5 148 147)) := give 149 r (by decide +kernel) (by decide +kernel)
  exact give 148 t (by decide +kernel) (by decide +kernel)

private def single : Rule (succAt 4 5) (imp (path 4) (path 5)) := by
  let Γ := [line 4 146 147,succAt 4 5]
  have p : Seq Γ (line 4 146 147) := Seq.top
  have a := (Seq.mp.liftTree choose).mp p.first
  have b := (Seq.mp.liftTree other).mp p.second.first
  have d : Seq Γ (path 5) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.obtainEx b.weak update (fresh (by decide +kernel)) (by decide +kernel)
  have w := OpenB.hide 147 d (fresh (by decide +kernel)) (by decide +kernel)
  exact (OpenB.hide 146 w (fresh (by decide +kernel)) (by decide +kernel)).intro.intro.proof

private def inductionStep : Tree (Induction.step (path 0)) := by
  have k : Seq [succAt 4 5,path 4] (imp (path 4) (path 5)) := (Seq.mp.liftTree single).mp Seq.top
  have e := Seq.gen 5 (k.mp (Seq.top.weak : Seq [succAt 4 5,path 4] (path 4))).intro
    (fresh (by decide +kernel))
  have t : Seq [] (Induction.step (path 0)) :=
    castSeq (Seq.gen 4 e.intro (fresh (by decide +kernel))) (by decide +kernel)
  exact t.proof

def linked : Rule start (Induction.result (path 0)) := by
  have a : Seq [start] (all 4 (imp (vacuous 4) (path 4))) := ⟨base⟩
  have b : Seq [start] (Induction.base (path 0)) := castSeq a (by decide +kernel)
  have s : Seq [start] (Induction.step (path 0)) := Seq.mp.liftTree inductionStep
  have d := Induction.proof (path 0) ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact (((Seq.mp.liftTree d).mp b).mp s).intro.proof

#print axioms linked
end LTF.UD1.AddAssoc
