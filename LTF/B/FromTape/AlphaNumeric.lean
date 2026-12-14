import LTF.B.FromTape.Prefix
import LTF.B.FromTape.ScanNumeral
import LTF.B.FromTape.ZFAx
import LTF.C.Alpha
import LTF.Integration.FixedTape

/-! Four literal proof blocks for the local binder in numeral tests.
The independent predicates quantify name 2. The implementation uses
name 7 in both slots of its simultaneous numeral recursion. -/
namespace LTF.B.FromTape.AlphaNumeric
open LTF.A.Model HeadCheck
open LTF.C.Hilbert (fromB toB roundtrip)

variable {M : Type} [Ops M] [IsPA M]

private def sourceZero (x : Nat) : Fm := .all 2 (.neg (.mem 2 x))

private def sourceSucc (x y : Nat) : Fm :=
  .all 2 (ZFHelpers.iffF (.mem 2 y) (ZFHelpers.orF (.mem 2 x) (.eq 2 x)))

private theorem zeroCode (x : Nat) :
    (num (sourceZero x).code : M) = Source.emptyAt (num x) := by
  simp only [sourceZero, Fm.code, B.node, encList, id_eq, numCons] <;> rfl

private theorem succCode (x y : Nat) :
    (num (sourceSucc x y).code : M) = Source.succAt (num x) (num y) := by
  simp only [sourceSucc, ZFHelpers.iffF, ZFHelpers.orF, ZFHelpers.andF,
    Fm.code, B.node, encList, id_eq, numCons] <;> rfl

/-- Only the outer binder is renamed. After both bodies use the same
fresh variable, the recursive check at depth zero compares them literally. -/
private theorem insert (a b : Fm)
    (h : LTF.C.Hilbert.Alpha.check 1 (fromB a) (fromB b) = true) (p : M) (hp : Scan.Valid p) :
    ∃ t, Extension Scan.Valid Scan.Has p (Source.impS (num a.code) (num b.code)) t := by
  let compiled := LTF.C.Hilbert.compile (LTF.C.Hilbert.Alpha.sound 1 (fromB a) (fromB b) h)
  have ok : B.check .zf compiled.val (.imp (toB (fromB a)) (toB (fromB b))) = true :=
    compiled.property
  rw [roundtrip, roundtrip] at ok
  obtain ⟨t,ext,_⟩ := Scan.appendNum hp (lift_check embedding ok)
  rw [Scan.impNum] at ext
  exact ⟨t,ext⟩

theorem zero0 (p : M) (hp : Scan.Valid p) :
    ∃ t, Extension Scan.Valid Scan.Has p
      (Source.impS (num (emptyAt 0).code) (Source.emptyAt (num 0))) t := by
  rw [← zeroCode]
  exact insert (emptyAt 0) (sourceZero 0) (by decide) p hp

theorem zero1 (p : M) (hp : Scan.Valid p) :
    ∃ t, Extension Scan.Valid Scan.Has p
      (Source.impS (num (emptyAt 1).code) (Source.emptyAt (num 1))) t := by
  rw [← zeroCode]
  exact insert (emptyAt 1) (sourceZero 1) (by decide) p hp

theorem succ10 (p : M) (hp : Scan.Valid p) :
    ∃ t, Extension Scan.Valid Scan.Has p
      (Source.impS (num (succAt 1 0).code) (Source.succAt (num 1) (num 0))) t := by
  rw [← succCode]
  exact insert (succAt 1 0) (sourceSucc 1 0) (by decide) p hp

theorem succ01 (p : M) (hp : Scan.Valid p) :
    ∃ t, Extension Scan.Valid Scan.Has p
      (Source.impS (num (succAt 0 1).code) (Source.succAt (num 0) (num 1))) t := by
  rw [← succCode]
  exact insert (succAt 0 1) (sourceSucc 0 1) (by decide) p hp

end LTF.B.FromTape.AlphaNumeric
