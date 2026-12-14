import LTF.UD1.Canonical
import LTF.UD1.ReverseView

namespace LTF.UD1.Exclusion
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)
open View
private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def above := ex 3 (ex 4 (conj (vacuous 3) (conj (eq 121 4) (mem 3 4))))
def under := ex 3 (ex 4 (conj (eq 121 3) (conj (Powers.expression 0 4) (mem 3 4))))
def inputs := conj powLaw (pow2 0 72)
def test := all 121 (imp (nt 121) (imp under (imp above (neg proposed))))

def positive : Rule above (pos 121) := by
  let p := conj (vacuous 3) (conj (eq 121 4) (mem 3 4))
  have d : Seq [above] (pos 121) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [p,ex 4 p,above]
    have v : Seq Γ p := Seq.top
    have a : Seq Γ (mem 3 121) := by
      have n : Seq (neg (mem 3 121)::Γ) (neg (mem 3 4)) :=
        eqMove v.second.first.weak (Seq.top (p:=neg (mem 3 121))) rfl
      exact Seq.raa v.second.second.weak n
    apply Seq.deny (Seq.pair v.first a).weak
    let k := all 157 (neg (conj (vacuous 157) (mem 157 121)))
    exact (Seq.top : Seq (k::Γ) k).inst 3 (by decide +kernel)
  exact d.intro.proof

def bounded : Map inputs under (mem 121 72) := by
  let p := conj (eq 121 3) (conj (Powers.expression 0 4) (mem 3 4))
  have d : Seq [under,inputs] (mem 121 72) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [p,ex 4 p,under,inputs]
    have h : Seq Γ inputs := Seq.top.weak.weak.weak
    have v : Seq Γ p := Seq.top
    have t := (Seq.mp.liftTree (Powers.thresholdFromLaw Powers.rightConversion)).mp h.first
    have e := (t.mp h.second).mp v.second.first
    have a : Seq Γ (mem 3 72) := eqMove e v.second.second rfl
    have n : Seq (neg (mem 121 72)::Γ) (neg (mem 3 72)) :=
      eqMove v.first.weak (Seq.top (p:=neg (mem 121 72))) rfl
    exact Seq.raa a.weak n
  exact d.intro.intro.proof

def changeGuards : Map inputs firstZero test :=
  thenMap (View.bind 121 (by decide +kernel)
    (arr bounded (arr (liftRule positive) (same (neg proposed)))))
    (liftRule (introGuard 121 _ _))

def translated : Rule exactCode test := by
  have h : Seq [exactCode] exactCode := Seq.top
  have s : Seq [exactCode] sized := h.first.first.first.first
  have u : Seq [exactCode] inputs := Seq.pair h.first.first.second.second.second
    s.second.second.first
  exact (((Seq.mp.liftTree changeGuards).mp u).mp ((Seq.mp.liftTree exclude).mp h)).intro.proof

private theorem leftHeight : Canonical.height test ≤ 300 := by decide +kernel

private theorem rightHeight : Canonical.height Witness.noEarly ≤ 300 := by decide +kernel

private theorem leftBound : test.bound ≤ 300 := by decide +kernel

private theorem rightBound : Witness.noEarly.bound ≤ 300 := by decide +kernel

private theorem sameNames : Canonical.norm id 300 test = Canonical.norm id 300 Witness.noEarly := by decide +kernel

def noEarly : Rule exactCode Witness.noEarly :=
  cut translated (Canonical.convert _ _ leftHeight rightHeight leftBound rightBound sameNames)

#print axioms noEarly
end LTF.UD1.Exclusion
