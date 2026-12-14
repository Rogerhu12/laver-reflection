import LTF.UD1.BoundView
import LTF.UD1.Reverse
import LTF.UD1.AddOne
import LTF.UD1.CompareSize

/-! D15. Read a cell whose row and result were given by numerals.
This conversion is in the opposite direction to the table witnesses. -/
namespace LTF.UD1.Exclusion
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)
open View
open GuardBounds (oneAtRow zeroAtOutput)
private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def setup := conj sizeHyp (conj oneAtRow zeroAtOutput)
def proposed := cell sizeTerm (lit 1) (eq 121) (lit 0)

def back : Map sizeHyp (evalAt 1 144) (eq 70 144) := by
  let Γ := [evalAt 1 144,sizeHyp]
  have h : Seq Γ sizeHyp := Seq.top.weak
  have e := ((Seq.mp.liftTree sizeBack).mp h).mp Seq.top
  have a : Seq Γ (imp (eq 144 50) (eq 70 50)) :=
    (Seq.ax (.eqChange 144 70 (eq 144 50) rfl)).mp e
  have u : Seq Γ (imp (eq 144 144) (eq 70 144)) := (Seq.gen 50 a (fresh (by decide +kernel))).inst 144 (by decide +kernel)
  exact (u.mp (Seq.ax (.refl 144))).intro.intro.proof

def backSize : Sub setup sizeTerm (eq 70) := by
  have u : Sub sizeHyp sizeTerm (eq 70) :=
    substitute (p:=sizeTerm) (q:=eq 70)
      (by unfold sizeTerm; rw [change_same]; exact back)
      (by decide +kernel) (by unfold sizeTerm; rw [change_same]; decide +kernel)
      (by intro i; unfold sizeTerm; rw [change_same]) (fun _ => rfl)
  exact fun i l v => strengthen project (u i l v)

def rowAt : Map setup (lit 1 144) (eq 120 144) := by
  let Γ := [lit 1 144,setup]
  have h : Seq Γ setup := Seq.top.weak
  have r : Seq Γ (imp oneAtRow (imp (lit 1 144) (eq 120 144))) :=
    ((Seq.mp.liftTree AddOne.oneUnique).inst 120 (by decide +kernel)).inst 144 (by decide +kernel)
  exact ((r.mp h.second.first).mp Seq.top).intro.intro.proof

def outAt : Map setup (lit 0 144) (eq 122 144) := by
  let Γ := [lit 0 144,setup]
  have h : Seq Γ setup := Seq.top.weak
  have t := Tree.generalize 8 (Tree.generalize 4 emptyUnique)
  have r : Seq Γ (imp zeroAtOutput (imp (lit 0 144) (eq 122 144))) :=
    ((Seq.mp.liftTree t).inst 122 (by decide +kernel)).inst 144 (by decide +kernel)
  exact ((r.mp h.second.second).mp Seq.top).intro.intro.proof

def oneView (i : Nat) := (lit 1 144).change 144 i
def zeroView (i : Nat) := (lit 0 144).change 144 i

def backRow : Sub setup oneView (eq 120) :=
  substitute (p:=oneView) (q:=eq 120)
    (by unfold oneView; rw [change_same]; exact rowAt)
    (by decide +kernel) (by unfold oneView; rw [change_same]; decide +kernel)
    (by intro i; unfold oneView; rw [change_same]) (fun _ => rfl)

def backOut : Sub setup zeroView (eq 122) :=
  substitute (p:=zeroView) (q:=eq 122)
    (by unfold zeroView; rw [change_same]; exact outAt)
    (by decide +kernel) (by unfold zeroView; rw [change_same]; decide +kernel)
    (by intro i; unfold zeroView; rw [change_same]) (fun _ => rfl)

def toDigit : Map setup proposed digit :=
  applyCell (d:=sizeTerm) (a:=oneView) (b:=eq 121) (x:=zeroView)
    (d':=eq 70) (a':=eq 120) (b':=eq 121) (x':=eq 122) (clear (by decide +kernel)) backSize backRow (reflSub (eq 121)) backOut

def firstZero := all 121 (imp (mem 121 72) (imp (pos 121) (neg proposed)))
def premise := conj sizeHyp (GuardBounds.guarded (neg digit))

def refute : Rule premise firstZero := by
  let Γ := [pos 121,mem 121 72,premise]
  have h : Seq Γ premise := Seq.top.weak.weak
  have i : Seq Γ (ex 120 oneAtRow) := Alpha.convert
    (Seq.mp.liftTree AddOne.oneExists) (by decide +kernel)
  have v : Seq Γ (ex 122 zeroAtOutput) := Alpha.convert (Seq.ax .empty) (by decide +kernel)
  have r : Seq Γ (neg proposed) := by
    apply Seq.obtainEx i _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx v.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := zeroAtOutput::oneAtRow::Γ
    have u : Seq Δ setup := Seq.pair h.first.weak.weak (Seq.pair Seq.top.weak Seq.top)
    have a : Seq Δ (mem 121 72) := Seq.top.weak.weak.weak
    have b : Seq Δ (pos 121) := Seq.top.weak.weak
    have n := ((((h.second.weak.weak.spec.mp u.second.first).spec.mp u.second.second).spec.mp a).mp b)
    exact Seq.deny (((Seq.mp.liftTree toDigit).mp u).weak.mp Seq.top) n.weak
  exact (Seq.gen 121 r.intro.intro (fresh (by decide +kernel))).intro.proof

def exclude : Rule exactCode firstZero :=
  cut (both (cut project sizeFacts) GuardBounds.reverseLookup) refute

#print axioms toDigit
#print axioms exclude
end LTF.UD1.Exclusion
