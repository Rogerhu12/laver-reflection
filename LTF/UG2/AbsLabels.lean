import LTF.UG2.AbsBounds
import LTF.UG2.AbsTriple

/-! The tag certificates for 0 through 4 use the internal induction
formula. The numeral test is read recursively via its predecessor. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Ordered (op)
open EntryCanon (query)
open Relation (fresh)
open Relativize (rel ident together negative arrow equiv bounded boundedEx)
open Small (witnessRel obtainRel)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
open SyntaxTags (label)
open Natural (natAt)

def measure (x : Nat) (p : Formula) := conj (imp p (here x)) (imp (here x) (reads p))

private def liftTag (k : Nat) (d : Rule (label k) (natAt 15))
    (e : Rule model (imp (here 15) (reads (label k)))) :
    Rule model (measure 15 (label k)) := by
  have h : Seq [model] model := Seq.top
  have w : Seq [model] (imp (natAt 15) (here 15)) :=
    h.second.second.first.first.inst 15 (by decide)
  have a : Seq [label k,model] (here 15) :=
    w.weak.mp ((Seq.mp.liftTree d).mp Seq.top)
  exact (Seq.pair a.intro ((Seq.mp.liftTree e).mp h)).intro.proof

private def base : Rule model (imp (here 15) (reads (label 0))) := by
  have h : Seq [model] model := Seq.top
  have t : Seq [model] (imp region (imp (here 15) (reads (label 0)))) :=
    (Seq.mp.liftTree (.generalize 4 vacuum)).inst 15 (by decide)
  exact (t.mp h.first.first).intro.proof

def label0 := liftTag 0 CodeClosure.n0 base

private def step (p : Formula) := neg (all 60 (imp p (neg (succAt 60 15))))
private def advance (p : Formula) (d : Rule model (measure 60 p)) :
    Rule model (imp (here 15) (reads (step p))) := by
  let Γ := [here 15,model]
  have h : Seq Γ model := Seq.top.weak
  have v := (Seq.mp.liftTree d).mp h
  have m : Seq (p::Γ) (here 60) := v.first.weak.mp Seq.top
  have a : Seq Γ (imp region (imp (bothHere 60 15) (reads (succAt 60 15)))) :=
    ((Seq.mp.liftTree (.generalize 4 (.generalize 5 Absolute.successor))).inst 60
      (by decide)).inst 15 (by decide)
  have y := (a.weak.mp h.first.first.weak).mp (Seq.pair m Seq.top.weak)
  have z := bounded 60 (fresh (by decide +kernel)) m (v.second.weak.mp Seq.top) (negative y)
  exact (negative z).intro.intro.proof

private def next1 : Rule model (imp (here 15) (reads (label 1))) := by
  let p := (label 0).change 15 60
  have t : Seq [] (imp model (measure 60 p)) :=
    (Seq.mp.liftTree (.generalize 15 label0)).inst 60 (by decide +kernel)
  have a : Seq [here 15,model] model := Seq.top.weak
  have u := ((Seq.mp.liftTree (advance p t.proof)).mp a).mp Seq.top
  have b : Seq [here 15,model] (reads (label 1)) :=
    (Seq.mp.liftTree (Alpha.sound 64 _ _ (by decide +kernel))).mp u
  exact b.intro.intro.proof

def label1 := liftTag 1 CodeClosure.n1 next1

private def next2 : Rule model (imp (here 15) (reads (label 2))) := by
  let p := (label 1).change 15 60
  have t : Seq [] (imp model (measure 60 p)) :=
    (Seq.mp.liftTree (.generalize 15 label1)).inst 60 (by decide +kernel)
  have a : Seq [here 15,model] model := Seq.top.weak
  have u := ((Seq.mp.liftTree (advance p t.proof)).mp a).mp Seq.top
  have b : Seq [here 15,model] (reads (label 2)) :=
    (Seq.mp.liftTree (Alpha.sound 64 _ _ (by decide +kernel))).mp u
  exact b.intro.intro.proof

def label2 := liftTag 2 CodeClosure.n2 next2

private def next3 : Rule model (imp (here 15) (reads (label 3))) := by
  let p := (label 2).change 15 60
  have t : Seq [] (imp model (measure 60 p)) :=
    (Seq.mp.liftTree (.generalize 15 label2)).inst 60 (by decide +kernel)
  have a : Seq [here 15,model] model := Seq.top.weak
  have u := ((Seq.mp.liftTree (advance p t.proof)).mp a).mp Seq.top
  have b : Seq [here 15,model] (reads (label 3)) :=
    (Seq.mp.liftTree (Alpha.sound 64 _ _ (by decide +kernel))).mp u
  exact b.intro.intro.proof

def label3 := liftTag 3 CodeClosure.n3 next3

private def next4 : Rule model (imp (here 15) (reads (label 4))) := by
  let p := (label 3).change 15 60
  have t : Seq [] (imp model (measure 60 p)) :=
    (Seq.mp.liftTree (.generalize 15 label3)).inst 60 (by decide +kernel)
  have a : Seq [here 15,model] model := Seq.top.weak
  have u := ((Seq.mp.liftTree (advance p t.proof)).mp a).mp Seq.top
  have b : Seq [here 15,model] (reads (label 4)) :=
    (Seq.mp.liftTree (Alpha.sound 64 _ _ (by decide +kernel))).mp u
  exact b.intro.intro.proof

def label4 := liftTag 4 CodeClosure.n4 next4

end LTF.UG2.Absolute
