import LTF.UD1.Canonical
import LTF.UD1.BoundView
import LTF.UD1.Digits

/-! D11. The witness for the last bounded variable is the same indexed
output that was stored by the forward half of the code. -/
namespace LTF.UD1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)
open View

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def allCells := every 120 (every 121 (someIndex 122 digit))

def onSquare : Rule packed allCells := by
  have h : Seq [packed] packed := Seq.top
  have d := (Seq.mp.liftTree Digits.supplied).mp h
  let Γ := [mem 121 70,mem 120 70,packed]
  have r : Seq Γ rowCol := Seq.pair Seq.top.weak Seq.top
  have e : Seq Γ (someIndex 122 digit) := by
    apply Seq.obtainEx (d.spec.spec.weak.weak.mp r) _ (fresh (by decide +kernel)) (by decide +kernel)
    let t := conj (mem 122 70) (conj Digits.product digit)
    have a : Seq (t::Γ) t := Seq.top
    exact Seq.witness 122 (Seq.pair a.first a.second.second)
  have u := Seq.gen 121 e.intro (fresh (by decide +kernel))
  exact (Seq.gen 120 u.intro (fresh (by decide +kernel))).intro.proof

def actual (a b x : Nat) := cell sizeTerm (eq a) (eq b) (eq x)
def checkedCells := universal 120 (universal 121 (existential 122 (actual 120 121 122)))

def translatedCells : Rule packed checkedCells :=
  withData onSquare (strengthen sizeFacts
    (underUniversal 120 (by decide +kernel) read120
      (underUniversal 121 (by decide +kernel) read121
        (underExistential 122 (by decide +kernel) show122 (withSize 120 121 122)))))

private theorem leftHeight : Canonical.height checkedCells ≤ 300 := by decide +kernel

private theorem rightHeight : Canonical.height Witness.cells ≤ 300 := by decide +kernel

private theorem leftBound : checkedCells.bound ≤ 300 := by decide +kernel

private theorem rightBound : Witness.cells.bound ≤ 300 := by decide +kernel

private theorem sameNames : Canonical.norm id 300 checkedCells = Canonical.norm id 300 Witness.cells := by decide +kernel

def cells : Rule packed Witness.cells :=
  cut translatedCells (Canonical.convert _ _ leftHeight rightHeight leftBound rightBound sameNames)

#print axioms onSquare
#print axioms translatedCells
#print axioms cells
end LTF.UD1
