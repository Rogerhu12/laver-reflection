import LTF.CHOICE.Code
import LTF.CHOICE.LiftAtomic
import LTF.CHOICE.CollapseTransfer

/-! A single definition of each of the ground tests used in forcing. -/
namespace LTF.CHOICE.Syntax.Coded
open G Lift
variable {i j k l m n : Nat}

theorem double : Coded (fun r a => Double r (a i) (a j) (a k)) := by
  unfold Double
  apply all
  exact iff' mem (either eq eq)

theorem op : Coded (fun r a => OP r (a i) (a j) (a k)) := by
  unfold OP
  apply ex
  apply ex
  apply both double
  exact both double double

theorem reads : Coded (fun r a => Reads r (a i) (a j) (a k)) := by
  unfold Reads
  apply ex
  exact both mem op

theorem maps : Coded (fun r a => MapsTo r (a i) (a j) (a k)) := by
  unfold MapsTo
  apply both
  · apply all
    apply imp mem
    apply ex
    apply ex
    exact both mem op
  apply both
  · apply all
    apply imp mem
    apply ex
    apply both reads
    apply all
    exact imp reads eq
  apply all
  apply all
  exact imp reads mem

theorem cell : Coded (fun r a => Cell r (a i) (a j) (a k) (a l)) := by
  unfold Cell
  apply ex
  exact both reads op

theorem below : Coded (fun r a => Raw.Below r (a i) (a j) (a k) (a l)) :=
  both mem reads

theorem active : Coded (fun r a => Raw.Active r (a i) (a j) (a k) (a l) (a m)) := by
  unfold Raw.Active
  apply ex
  exact both mem (both reads reads)

theorem matching : Coded (fun r a => Raw.Match r (a i) (a j) (a k) (a l) (a m) (a n)) := by
  unfold Raw.Match
  apply all
  apply imp below
  apply all
  apply imp active
  apply ex
  apply ex
  exact both below (both active cell)

theorem certificate : Coded (fun r a => Raw.Certificate r (a i) (a j) (a k)) := by
  unfold Raw.Certificate
  apply all
  apply all
  apply all
  exact imp cell (both matching matching)

theorem equates : Coded (fun r a => Raw.Equates r (a i) (a j) (a k) (a l) (a m)) := by
  unfold Raw.Equates
  apply ex
  exact both certificate cell

theorem linked : Coded (fun r a => ∃ z, Raw.Active r (a i) (a j) (a m) (a k) z ∧
    Raw.Equates r (a i) (a j) (a k) (a l) z) := by
  apply ex
  exact both active equates

#print axioms equates
end LTF.CHOICE.Syntax.Coded
