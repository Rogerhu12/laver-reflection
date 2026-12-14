import LTF.UD1.Nested
import LTF.UD1.Comparison

/-! The two graph decompositions are local to two proposed queries.
Neither the quantified code nor the external input is generalized
while their arithmetic facts are being compared. -/
namespace LTF.UD1.ReadNested
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Comparison (facts alternate)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def queries := conj arithmetic (conj inside (conj (mem 123 70)
  (conj (facts 122 160 161) alternate)))

def compareAt (split : Rule queries Nested.dataAt) : Rule queries (eq 122 123) := by
  have h : Seq [queries] queries := Seq.top
  have c := (Seq.mp.liftTree split).mp h
  exact ((Seq.mp.liftTree Nested.derive).mp (Seq.pair c h.first.second.first)).intro.proof

private def context := [alternate,facts 122 160 161,mem 123 70,inside,arithmetic]
private def pairOf : Seq context queries := by
  have a : Seq context arithmetic := Seq.top.weak.weak.weak.weak
  have b : Seq context inside := Seq.top.weak.weak.weak
  exact Seq.pair a (Seq.pair b (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)))

private def closeSecond (split : Rule queries Nested.dataAt) :
    Seq [facts 122 160 161,mem 123 70,inside,arithmetic] Comparison.contrast := by
  have y := (Seq.mp.liftTree (compareAt split)).mp pairOf
  have a := Seq.gen 147 y.intro (fresh (by decide))
  exact Seq.gen 146 a (fresh (by decide))

def pointwise (split : Rule queries Nested.dataAt) :
    Rule arithmetic Comparison.pointwise := by
  have a := Seq.gen 161 (closeSecond split).intro (fresh (by decide))
  have b := Seq.gen 160 a (fresh (by decide))
  have c := Seq.gen 123 b.intro (fresh (by decide))
  have d := Seq.gen 122 c.intro (fresh (by decide))
  exact (Seq.gen 120 (Seq.gen 121 d (fresh (by decide))) (fresh (by decide))).intro.proof

def uniqueDigit (split : Rule queries Nested.dataAt) : Rule packed decode :=
  Comparison.uniqueDigit (cut project (pointwise split))

#print axioms pointwise
#print axioms uniqueDigit

end LTF.UD1.ReadNested
