import LTF.UD1.Views
import LTF.UD1.PowerStep
import LTF.UD1.PowerUnique
import LTF.UD1.Address

/-! The product contributed at the end of a prefix already contains
the scale for every earlier digit. Descending one index moves one
factor B to the right argument of the product. -/
set_option maxRecDepth 8192

namespace LTF.UD1.PowerFactor
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)
open Iteration (N fresh give)
open Radix (pow mul)
open View (recast)

def association := all 140 (all 141 (all 142 (all 143 (all 144 (all 145
  (imp (conj (mul 140 141 143) (conj (mul 141 142 144) (mul 143 142 145)))
    (mul 140 144 145)))))))

def factored := ex 149 (ex 150 (conj (mul 134 149 150) (mul 131 150 138)))
def before := conj (mem 128 4) (conj (pow 134 128 131)
  (conj (pow 134 4 136) (mul 136 123 138)))
def prev := conj (nat 132) (pow 134 4 132)
def raised := conj (nat 133) (mul 132 134 133)
def factor := conj (nat 135) (mul 134 123 135)

def previous : Rule powLaw (imp (conj (nat 134) (nat 4)) (ex 132 prev)) := by
  let H := conj (nat 134) (nat 4)
  let V := conj (nat 142) (pow 134 4 142)
  have h : Seq [H,powLaw] powLaw := Seq.top.weak
  have g := (Seq.mp.liftTree (Address.existence B.ArithGraph.exponentiation)).mp h
  have a : Seq [H,powLaw] (imp H (ex 142 V)) :=
    recast (((g).inst 134 (by decide +kernel)).inst 4 (by decide +kernel)) (by decide +kernel)
  have d : Seq [H,powLaw] (ex 132 prev) := by
    apply Seq.obtainEx (a.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact give 142 (Seq.top (p:=V)) (by decide +kernel) (by decide +kernel)
  exact d.intro.intro.proof

def advance : Rule mulLaw (imp (conj (nat 132) (nat 134)) (ex 133 raised)) := by
  let H := conj (nat 132) (nat 134)
  let V := conj (nat 142) (mul 132 134 142)
  have h : Seq [H,mulLaw] mulLaw := Seq.top.weak
  have g := (Seq.mp.liftTree (Address.existence B.ArithGraph.multiplication)).mp h
  have a : Seq [H,mulLaw] (imp H (ex 142 V)) :=
    recast (((g).inst 132 (by decide +kernel)).inst 134 (by decide +kernel)) (by decide +kernel)
  have d : Seq [H,mulLaw] (ex 133 raised) := by
    apply Seq.obtainEx (a.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact give 142 (Seq.top (p:=V)) (by decide +kernel) (by decide +kernel)
  exact d.intro.intro.proof

def extra : Rule mulLaw (imp (conj (nat 134) (nat 123)) (ex 135 factor)) := by
  let H := conj (nat 134) (nat 123)
  let V := conj (nat 142) (mul 134 123 142)
  have h : Seq [H,mulLaw] mulLaw := Seq.top.weak
  have g := (Seq.mp.liftTree (Address.existence B.ArithGraph.multiplication)).mp h
  have a : Seq [H,mulLaw] (imp H (ex 142 V)) :=
    recast (((g).inst 134 (by decide +kernel)).inst 123 (by decide +kernel)) (by decide +kernel)
  have d : Seq [H,mulLaw] (ex 135 factor) := by
    apply Seq.obtainEx (a.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact give 142 (Seq.top (p:=V)) (by decide +kernel) (by decide +kernel)
  exact d.intro.intro.proof

def unique := Tree.generalize 140 (Tree.generalize 141
  (Tree.generalize 144 (Tree.generalize 145 Powers.outputs)))

def at5 : Rule powLaw (imp (pow 134 5 133) (imp (pow 134 5 136) (eq 133 136))) := by
  have h : Seq [] (imp powLaw (imp (pow 134 5 133) (imp (pow 134 5 136) (eq 133 136)))) :=
    recast (((((Seq.mp.liftTree unique).inst 134 (by decide +kernel)).inst 5 (by decide +kernel)).inst 133 (by decide +kernel)).inst 136 (by decide +kernel)) (by decide +kernel)
  exact h.proof

def at4 : Rule powLaw (imp (pow 134 4 131) (imp (pow 134 4 132) (eq 131 132))) := by
  have h : Seq [] (imp powLaw (imp (pow 134 4 131) (imp (pow 134 4 132) (eq 131 132)))) :=
    recast (((((Seq.mp.liftTree unique).inst 134 (by decide +kernel)).inst 4 (by decide +kernel)).inst 131 (by decide +kernel)).inst 132 (by decide +kernel)) (by decide +kernel)
  exact h.proof

def nextPower : Rule (Radix.step 134 132 133) (pow 134 5 133) := by
  have u := Tree.generalize 140 (Tree.generalize 139 (Tree.generalize 142 Radix.powerStep))
  have v : Seq [] (imp (Radix.step 134 132 133) (pow 134 5 133)) :=
    recast ((((Seq.mp.liftTree u).inst 134 (by decide +kernel)).inst 132 (by decide +kernel)).inst 133 (by decide +kernel)) (by decide +kernel)
  exact v.proof

def update := imp (conj (mul 132 134 133) (conj (mul 134 123 135) (mul 133 123 138)))
    (mul 132 135 138)

def regroup : Rule association update := by
  have a : Seq [association] association := Seq.top
  have t : Seq [association] (all 143 (all 144 (all 145
      (imp (conj (mul 132 134 143) (conj (mul 134 123 144) (mul 143 123 145)))
        (mul 132 144 145))))) :=
    recast ((((a).inst 132 (by decide +kernel)).inst 134 (by decide +kernel)).inst 123 (by decide +kernel)) (by decide +kernel)
  have d : Seq [association] update :=
    recast ((((t).inst 133 (by decide +kernel)).inst 135 (by decide +kernel)).inst 138 (by decide +kernel)) (by decide +kernel)
  exact d.intro.proof

def relation := conj (pow 134 4 132) (conj (mul 134 123 135) (mul 132 135 138))
def stepData := conj association (conj powLaw (conj (succAt 4 5)
  (conj (pow 134 5 136) (mul 136 123 138))))
def product : Rule stepData (imp prev (imp raised (imp factor relation))) := by
  let Γ := [factor,raised,prev,stepData]
  have h : Seq Γ stepData := Seq.top.weak.weak.weak
  have p : Seq Γ prev := Seq.top.weak.weak
  have r : Seq Γ raised := Seq.top.weak
  have q : Seq Γ factor := Seq.top
  have t := h.second.second
  have step := (Seq.mp.liftTree nextPower).mp (Seq.pair t.first (Seq.pair p.second r))
  have e := (((Seq.mp.liftTree at5).mp h.second.first).mp step).mp t.second.first
  have a : Seq Γ (mul 133 123 138) := by
    have n : Seq (neg (mul 133 123 138)::Γ) (neg (mul 136 123 138)) :=
      recast (eqMove e.weak (Seq.top (p:=neg (mul 133 123 138))) (by decide +kernel)) (by decide +kernel)
    exact Seq.raa t.second.second.weak n
  have u := ((Seq.mp.liftTree regroup).mp h.first).mp (Seq.pair r.second (Seq.pair q.second a))
  exact (Seq.pair p.second (Seq.pair q.second u)).intro.intro.intro.intro.proof

#print axioms product
end LTF.UD1.PowerFactor
