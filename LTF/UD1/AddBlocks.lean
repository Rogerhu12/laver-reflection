import LTF.UD1.Inst
import LTF.UD1.AddGap
import LTF.UD1.Scale

/-! Apply the block separation proof to the B arithmetic graphs.
The intermediate sums i+b come from the addition field of arithmetic. -/
namespace LTF.UD1.AddBlocks
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)
open AddOrder (route history)
open OpenB (read)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def add (x y z : Fin 165) := read (B.ArithGraph.addition x y z)
private def localAdd (x y z : Fin 160) := read (B.ArithGraph.addition x y z)
private def result := conj (nat 142) (conj (localAdd 156 140 142)
  (all 143 (imp (localAdd 156 140 143) (eq 142 143))))
private def inputs := conj addLaw (inductiveAtZero.change 0 140)
private def context := [inductiveAtZero.change 0 156,inputs]

private def pick : Seq context (ex 142 result) := by
  have h : Seq context inputs := Seq.top.weak
  have w : Seq context (imp (conj (nat 156) (nat 140)) (ex 142 result)) :=
    Inst.atPair h.first 156 140 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have x : Seq context (inductiveAtZero.change 0 156) := Seq.top
  have a : Seq context (nat 156) := Alpha.convert x (by decide)
  have b : Seq context (nat 140) := Alpha.convert h.second (by decide)
  exact w.mp (Seq.pair a b)

private def convert : Rule (localAdd 156 140 142) (add 156 140 142) := by
  have d : Seq [] (imp (localAdd 156 140 142) (add 156 140 142)) :=
    by
      have t : Seq [] (all 142 (imp (localAdd 156 140 142) (add 156 140 142))) :=
        Inst.atPair (Seq.mp.liftTree Scale.liftAdd) 156 140 (by decide)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
      exact t.spec
  exact d.proof

private def left156 : Rule (add 156 140 150) (history 156 150) := by
  have d : Seq [] (imp (add 156 140 150) (history 156 150)) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 162 AddOrder.extract)) 156 (by decide +kernel) (by decide +kernel)
  exact d.proof

private def right142 : Rule (add 156 140 142) (history 156 142) := by
  have d : Seq [] (imp (add 156 140 142) (history 156 142)) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 150 left156)) 142 (by decide +kernel) (by decide +kernel)
  exact d.proof

private def choose : Seq context (ex 150 (history 156 150)) := by
  apply Seq.obtainEx pick _ (fresh (by decide)) (by decide)
  have h : Seq (result::context) result := Seq.top
  have x := (Seq.mp.liftTree (cut convert right142)).mp h.second.first
  let p := history 156 150
  have n : Seq (all 150 (neg p)::result::context) (all 150 (neg p)) := Seq.top
  exact Seq.deny x.weak (n.inst 142 (by decide))

def table : Rule inputs AddGap.table := by
  have g := Seq.gen 156 choose.intro (fresh (by decide))
  have u : Seq [inputs] (imp (inductiveAtZero.change 0 162) (ex 150 (history 162 150))) :=
    g.inst 162 (by decide)
  exact (Seq.gen 162 u (fresh (by decide))).intro.proof

private def left139 : Rule (add 139 140 150) (history 139 150) := by
  have d : Seq [] (imp (add 139 140 150) (history 139 150)) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 162 AddOrder.extract)) 139 (by decide +kernel) (by decide +kernel)
  exact d.proof

private def middle141 : Rule (add 139 141 150) (ex 165 (route 165 139 141 150)) := by
  have d : Seq [] (imp (add 139 141 150) (ex 165 (route 165 139 141 150))) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 140 left139)) 141 (by decide +kernel) (by decide +kernel)
  exact d.proof

def first : Rule (add 139 141 151) (ex 165 (route 165 139 141 151)) := by
  have d : Seq [] (imp (add 139 141 151) (ex 165 (route 165 139 141 151))) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 150 middle141)) 151 (by decide +kernel) (by decide +kernel)
  exact d.proof

private def left141 : Rule (add 141 140 150) (history 141 150) := by
  have d : Seq [] (imp (add 141 140 150) (history 141 150)) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 162 AddOrder.extract)) 141 (by decide +kernel) (by decide +kernel)
  exact d.proof

private def second : Rule (add 141 140 149) (history 141 149) := by
  have d : Seq [] (imp (add 141 140 149) (history 141 149)) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 150 left141)) 149 (by decide +kernel) (by decide +kernel)
  exact d.proof

def adjacent := conj addLaw (conj (mem 139 140)
  (conj (add 139 141 151) (add 141 140 149)))

def gap : Rule adjacent (mem 151 149) := by
  have h : Seq [adjacent] adjacent := Seq.top
  have y := h.second.second.second
  have v : Seq [adjacent] (inductiveAtZero.change 0 140) := Alpha.convert y.second.first (by decide)
  have q := (Seq.mp.liftTree table).mp (Seq.pair h.first v)
  have a := (Seq.mp.liftTree first).mp h.second.second.first
  have b := (Seq.mp.liftTree second).mp y
  have t : Seq [adjacent] AddGap.sums := Seq.pair q (Seq.pair h.second.first (Seq.pair a b))
  exact ((Seq.mp.liftTree AddGap.gap).mp t).intro.proof

#print axioms table
#print axioms gap

end LTF.UD1.AddBlocks
