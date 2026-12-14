import LTF.UD1.QuotientBound
import LTF.UD1.CellWrite

/-! The earlier digit is witnessed for the new code by the updated
quotient, the same old remainder and the same address. The old sum
at slot 126 has left the local context before that name is used for
the successor of the new code. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Quotient
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh)
open Radix (add mul pow)
open GraphStep (castSeq)
open PackingPrefix (address)

def source := conj addLaw (conj (nat 70) (conj (N 137) (conj (N 129)
  (conj (succAt 70 134) (conj address (conj (pow 134 128 131)
    (conj (mem 122 134) (conj (mem 129 131) (conj old increase)))))))))

private def frame := conj addLaw (conj (nat 70) (conj (N 137) (conj (N 129)
  (conj (succAt 70 134) (conj address (conj (pow 134 128 131)
    (conj (mem 122 134) (mem 129 131))))))))

private def common := conj (conj one (add 70 124 134))
  (conj (pow 134 128 131) (add 137 124 126))
private def guards := conj (N 125) (conj (N 129)
  (conj (mem 122 134) (conj (mem 125 126) (mem 129 131))))
private def complete := conj address (conj common (conj guards equation))

private def store : Rule complete Append.writtenAt := by
  have h : Seq [] (imp complete Append.writtenAt) :=
    castSeq (((Seq.mp.liftTree (Tree.generalize 136 (Tree.generalize 138
      CellWrite.earlier))).inst 131 (by decide +kernel)).inst 154 (by decide +kernel)) (by decide +kernel)
  exact h.proof

private def atSuccessor := conj one (conj (succAt 137 126) (conj frame updated))
private def commonAt : Rule atSuccessor common := by
  have h : Seq [atSuccessor] atSuccessor := Seq.top
  have f := h.second.second.first
  have t := f.second.second.second.second
  have p := (((Seq.mp.liftTree AddOne.atSize).mp f.first).mp f.second.first).mp h.first
  have b := p.second.mp t.first
  have n : Seq [atSuccessor] (nat 137) := Alpha.convert f.second.second.first (by decide +kernel)
  have q : Seq [atSuccessor] (imp (nat 137) (imp one (iff (add 137 124 126) (succAt 137 126)))) :=
    castSeq ((((Seq.mp.liftTree AddOne.comparison).mp f.first).inst
      137 (by decide +kernel)).inst 126 (by decide +kernel)) (by decide +kernel)
  have r := ((q.mp n).mp h.first).second.mp h.second.first
  exact (Seq.pair (Seq.pair h.first b) (Seq.pair t.second.second.first r)).intro.proof

private def write : Rule atSuccessor Append.writtenAt := by
  have h : Seq [atSuccessor] atSuccessor := Seq.top
  have f := h.second.second.first
  have t := f.second.second.second
  have e := h.second.second.second
  have a := t.second.second.first
  have b := t.second.second.second.second
  have v := (Seq.mp.liftTree limit).mp (Seq.pair f.second.second.first
    (Seq.pair h.second.first (Seq.pair b.first (Seq.pair b.second e.second))))
  have g : Seq [atSuccessor] guards := Seq.pair e.first
    (Seq.pair t.first (Seq.pair b.first (Seq.pair v b.second)))
  have c := (Seq.mp.liftTree commonAt).mp h
  exact ((Seq.mp.liftTree store).mp (Seq.pair a (Seq.pair c (Seq.pair g e.second)))).intro.proof

private def assess : Rule frame (imp updated Append.writtenAt) := by
  let Γ := [updated,frame]
  have h : Seq Γ frame := Seq.top.weak
  have e : Seq Γ updated := Seq.top
  have u : Seq Γ (ex 124 one) := Seq.mp.liftTree AddOne.oneExists
  have r : Seq Γ (imp (N 137) (ex 5 (succAt 137 5))) :=
    (Seq.mp.liftTree Iteration.supply).inst 137 (by decide +kernel)
  have v : Seq Γ (ex 126 (succAt 137 126)) := Alpha.convert (r.mp h.second.second.first) (by decide +kernel)
  have d : Seq Γ Append.writtenAt := by
    apply Seq.obtainEx v _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx u.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (Seq.mp.liftTree write).mp
      (Seq.pair Seq.top (Seq.pair Seq.top.weak (Seq.pair h.weak.weak e.weak.weak)))
  exact d.intro.intro.proof

private def forget : Rule frame (imp result Append.writtenAt) := by
  let Γ := [updated,frame]
  have d : Seq Γ Append.writtenAt := ((Seq.mp.liftTree assess).mp Seq.top.weak).mp Seq.top
  have w := OpenB.hide 154 d (fresh (by decide +kernel)) (by decide +kernel)
  have y := OpenB.hide 133 w (fresh (by decide +kernel)) (by decide +kernel)
  have x := OpenB.hide 132 y (fresh (by decide +kernel)) (by decide +kernel)
  exact (OpenB.hide 125 x (fresh (by decide +kernel)) (by decide +kernel)).intro.intro.proof

def finish (dist : Tree MulAssoc.expansion) : Rule source Append.writtenAt := by
  have h : Seq [source] source := Seq.top
  have t := h.second.second.second.second
  have p := t.second.second
  have a := p.second.second
  have r := (Seq.mp.liftTree (revise dist)).mp (Seq.pair h.first a.second)
  have s := Seq.pair p.first (Seq.pair p.second.first a.first)
  have f : Seq [source] frame := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first (Seq.pair h.second.second.second.first
      (Seq.pair t.first (Seq.pair t.second.first s)))))
  exact (((Seq.mp.liftTree forget).mp f).mp r).intro.proof

#print axioms finish
end LTF.UD1.Quotient
