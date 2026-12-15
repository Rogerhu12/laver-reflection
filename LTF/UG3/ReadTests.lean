import LTF.UG3.Relative
import LTF.UG3.Transfer

/-! Exactly the formulas read from the two internal truth graphs.
For a nested subset test use a slot whose previous value is no longer
needed in that subformula. The three outside parameters are restored
when the subformula ends. -/
namespace LTF.UG3.Relative
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open Three (Proves atom combine)
open EntryCanon (query)
set_option maxRecDepth 8192

private def subAt (r z v : Nat) := all 33 (imp (mem 33 r) (imp (mem 33 z) (mem 33 v)))
private def powerAt (r : Nat) := all 34 (imp (mem 34 r)
  (imp (subAt r 34 31) (mem 34 32)))
private def inside (r z : Nat) := all 31 (imp (mem 31 r)
  (imp (mem 31 z) (all 32 (imp (mem 32 r) (imp (mem 32 31) (mem 32 33))))))
private def supportAt (r : Nat) := all 34 (imp (mem 34 r)
  (imp (mem 34 32) (inside r 34)))
private def cutAt (r : Nat) := all 34 (imp (mem 34 r)
  (imp (mem 34 31) (imp (inside r 34) (mem 34 32))))

private theorem n31 : Three.Name 31 := by unfold Three.Name; decide
private theorem n32 : Three.Name 32 := by unfold Three.Name; decide
private theorem n33 : Three.Name 33 := by unfold Three.Name; decide
private theorem n34 : Three.Name 34 := by unfold Three.Name; decide

private def subCode : Proves (subAt 3 31 32) (subAt 4 31 32) :=
  Three.bind 33 n33 (combine (atom 33 31 n33 n31) (atom 33 32 n33 n32)
    (by constructor <;> decide)) (by constructor <;> decide)

private def powerCode : Proves (powerAt 3) (powerAt 4) :=
  Three.bind 34 n34
    (combine (Three.bind 33 n33 (combine (atom 33 34 n33 n34) (atom 33 31 n33 n31)
      (by constructor <;> decide)) (by constructor <;> decide))
      (atom 34 32 n34 n32) (by constructor <;> decide))
    (by constructor <;> decide)

private def inner33 : Proves (inside 3 33) (inside 4 33) :=
  Three.bind 31 n31
    (combine (atom 31 33 n31 n33)
      (Three.bind 32 n32 (combine (atom 32 31 n32 n31) (atom 32 33 n32 n33)
        (by constructor <;> decide)) (by constructor <;> decide))
      (by constructor <;> decide))
    (by constructor <;> decide)

private def inner34 : Proves (inside 3 34) (inside 4 34) :=
  Three.bind 31 n31
    (combine (atom 31 34 n31 n34)
      (Three.bind 32 n32 (combine (atom 32 31 n32 n31) (atom 32 33 n32 n33)
        (by constructor <;> decide)) (by constructor <;> decide))
      (by constructor <;> decide))
    (by constructor <;> decide)

private def supportCode : Proves (supportAt 3) (supportAt 4) :=
  Three.bind 34 n34 (combine (atom 34 32 n34 n32) inner34
    (by constructor <;> decide)) (by constructor <;> decide)

private def cutCode : Proves (cutAt 3) (cutAt 4) :=
  Three.bind 34 n34 (combine (atom 34 31 n34 n31)
    (combine inner34 (atom 34 32 n34 n32) (by constructor <;> decide))
    (by constructor <;> decide)) (by constructor <;> decide)

private def param := conj OpenB.elementary Three.pairs
private def conditionAt (r s t v : Nat) := all 70 (imp (mem 70 r)
  (imp (mem 70 s) (imp (bounded r 70 v) (mem 70 t))))
private def limited (r t v : Nat) := all 70 (imp (mem 70 r) (imp (mem 70 t) (bounded r 70 v)))

def localTests := conj (imp (restricted 3 31 32 33) (restricted 4 41 42 43))
  (conj (imp (subsets 3 31 32) (subsets 4 41 42)) (iff (included 3 31 32) (included 4 41 42)))

private def tested : Rule param localTests := by
  have h : Seq [param] param := Seq.top
  have a : Seq [param] (iff (bounded 3 33 33) (bounded 4 43 43)) :=
    Alpha.convert ((Seq.mp.liftTree (Three.transfer inner33 (by constructor <;> decide))).mp h)
      (by decide)
  have b : Seq [param] (iff (limited 3 32 33) (limited 4 42 43)) :=
    Alpha.convert ((Seq.mp.liftTree (Three.transfer supportCode (by constructor <;> decide))).mp h)
      (by decide)
  have c : Seq [param] (iff (conditionAt 3 31 32 33) (conditionAt 4 41 42 43)) :=
    Alpha.convert ((Seq.mp.liftTree (Three.transfer cutCode (by constructor <;> decide))).mp h)
      (by decide)
  have d : Seq [param] (iff (subsets 3 31 32) (subsets 4 41 42)) :=
    Alpha.convert ((Seq.mp.liftTree (Three.transfer powerCode (by constructor <;> decide))).mp h)
      (by decide)
  have e : Seq [param] (iff (included 3 31 32) (included 4 41 42)) :=
    Alpha.convert ((Seq.mp.liftTree (Three.transfer subCode (by constructor <;> decide))).mp h)
      (by decide)
  have k : Seq [restricted 3 31 32 33,param] (restricted 3 31 32 33) := Seq.top
  have u := Seq.pair (a.first.weak.mp k.first) (Seq.pair (b.first.weak.mp k.second.first)
    (c.first.weak.mp k.second.second))
  exact (Seq.pair u.intro (Seq.pair d.first e)).intro.proof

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

end LTF.UG3.Relative
