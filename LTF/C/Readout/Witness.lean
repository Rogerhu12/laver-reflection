import LTF.Integration.FixedTape
import LTF.C.Alpha

/-!
# Introducing the two witnesses in the concrete arithmetic translation

The level and code are free set variables 1 and 2 in the input of this
rule. All arithmetic tests refer to those very objects, using B's graph
formulas. The threshold remains in slot 0. This file supplies the
introduction rule only. It does not assert existence of a table code.
-/
namespace LTF.C.Hilbert.Readout.Witness
open LTF Formula
open Laver.Arith
open Laver.Arith.Term (var num add mul pow)
open Statement (inductiveAtZero)

private def env : Fin 3 → Fin 3 :=
  B.ArithGraph.extend (B.ArithGraph.extend (id : Fin 1 → Fin 1))

def read (f : BForm 3) := fromB (B.ArithGraph.formula f.toForm env).body
def level : Term 3 := var 1
def digits : Term 3 := var 0
def size : Term 3 := pow (num 2) level
def threshold : Term 3 := pow (num 2) (var 2)
def smallCode := read (.lt digits (pow (add size (num 1)) (mul size size)))
def cells := read (smallF size digits)
def generator := read (firstF size digits)
def distrib := read (distribF size digits)
def large := read (.neg (.lt size threshold))
def noEarly := read (.all threshold (.imp (.lt (num 0) (var 0))
  (.neg (cellF size.lift digits.lift (num 1) (var 0) (num 0)))))

def positive := ex 3 (conj (vacuous 3) (mem 3 1))
def checks := conj smallCode (conj (conj cells (conj generator distrib)) (conj large noEarly))
def witnesses := conj (inductiveAtZero.change 0 1)
  (conj (inductiveAtZero.change 0 2) (conj positive checks))

private def natural₁ := fromB (B.ArithGraph.natural (Fin.last 1)).body
private def natural₂ := fromB (B.ArithGraph.natural (Fin.last 2)).body

private def positiveAtom : Tree (imp positive (read (.lt (num 0) level))) := by
  let a := conj (vacuous 3) (mem 3 1)
  let b := conj (vacuous 3) (conj (eq 1 4) (mem 3 4))
  have h : Seq [a] a := Seq.top
  have w : Seq [a] (ex 4 b) := by
    apply Seq.deny (Seq.pair h.first (Seq.pair (Seq.ax (.refl 1)) h.second)).weak
    have n : Seq [all 4 (neg b),a] (all 4 (neg b)) := Seq.top
    exact n.inst 1 (by decide)
  exact Stage.liftEx 3 w.intro.proof

private def introNat {Γ : List Formula} {p q : Formula} (i : Nat)
    (h : Seq Γ p) (k : Seq Γ q) : Seq Γ (neg (all i (imp p (neg q)))) :=
  Seq.deny k.weak (Seq.top.spec.mp h.weak)

def introduce : Tree (imp witnesses (fromB B.sigmaHat.body)) := by
  have h : Seq [witnesses] witnesses := Seq.top
  have a : Seq [witnesses] natural₁ := Alpha.convert h.first (by decide)
  have b : Seq [witnesses] natural₂ := Alpha.convert h.second.first (by decide)
  have p := (Seq.mp.liftTree positiveAtom).mp h.second.second.first
  have m : Seq [witnesses] (read matrix) := Seq.pair p h.second.second.second
  exact (introNat 1 a (introNat 2 b m)).intro.proof

theorem checkedIntroduction :
    B.Prf .zf (code introduce) (B.Fm.imp (toB witnesses) B.sigmaHat.body).code = true := by
  have h := checked introduce
  rw [toB,roundtrip] at h
  exact h

end LTF.C.Hilbert.Readout.Witness
