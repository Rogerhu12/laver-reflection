/- Adapted for the G14 column construction from LTF/UG3/ReadTests.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Relative
import LTF.UG2.Column.Transfer

namespace LTF.UG2.Column.Relative
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open Three (Proves atom combine)
open EntryCanon (query)
set_option maxRecDepth 8192

private def subAt (r z v : Nat) := all 33 (imp (mem 33 r) (imp (mem 33 z) (mem 33 v)))
private theorem n31 : Three.Name 31 := by unfold Three.Name; decide
private theorem n32 : Three.Name 32 := by unfold Three.Name; decide
private theorem n33 : Three.Name 33 := by unfold Three.Name; decide
private def subCode : Proves (subAt 3 31 32) (subAt 4 31 32) :=
  Three.bind 33 n33 (combine (atom 33 31 n33 n31) (atom 33 32 n33 n32)
    (by constructor <;> decide)) (by constructor <;> decide)

private def param := conj OpenB.elementary Three.pairs
def localTests := iff (included 3 31 32) (included 4 41 42)

private def tested : Rule param localTests := by
  have h : Seq [param] param := Seq.top
  have e : Seq [param] localTests :=
    Alpha.convert ((Seq.mp.liftTree (Three.transfer subCode (by constructor <;> decide))).mp h)
      (by decide)
  exact e.intro.proof

def entries (j s t v x y z : Nat) := conj (query j s x) (conj (query j t y) (query j v z))

/-- Fill the unused fourth coordinate with the last parameter. -/
def readTests : Rule (conj OpenB.elementary (entries 5 31 32 33 41 42 43)) localTests := by
  let p := conj OpenB.elementary (entries 5 31 32 33 41 42 43)
  have h : Seq [p] p := Seq.top
  have t : Seq [p] (imp (conj OpenB.elementary (conj (query 5 31 41)
      (conj (query 5 32 42) (conj (query 5 33 43) (query 5 33 43))))) localTests) :=
    ((Seq.mp.liftTree (.generalize 34 (.generalize 44 tested))).inst 33
      (by decide +kernel)).inst 43 (by decide +kernel)
  exact (t.mp (Seq.pair h.first (Seq.pair h.second.first (Seq.pair h.second.second.first
    (Seq.pair h.second.second.second h.second.second.second))))).intro.proof

end LTF.UG2.Column.Relative
