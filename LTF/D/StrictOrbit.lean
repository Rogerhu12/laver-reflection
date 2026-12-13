import LTF.D.Midpoint
import LTF.D.ColumnMotion
import LTF.D.LastStep

/-! The midpoint entry forces strict motion. A single valid lower table
at the input level suffices, regardless of the code of the upper table. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Supply (tableOK column)
open LTF.D.Internal.Path (raiseOK okSub walk)
variable {n m : Nat} {Γ : Context n} {s M N B H x y : Term n}

theorem firstMid (l : Proof Γ (tableOK (Laver.Arith.next x) N)) :
    Proof Γ (midpoint x N) :=
  Step.midpointZero (M := N) (a := num 1) x
    (.pair l.snd.snd.snd (.pair l.snd.fst l.snd.fst))
    (rightLt (selfNext (num 0)) (sym (.base (.numeral 0))))

theorem strictHere (f : Proof Γ (tableOK s M)) (r : Proof Γ (actionF s M (num 1) x y))
    (l : Proof Γ (tableOK (Laver.Arith.next x) N)) : Proof Γ (.lt x y) :=
  (atImage f r l).snd.mp (firstMid l)

def level (s : Term n) : Form n := .ex (tableOK s.lift (var 0))

theorem levelSub (s : Term n) (σ : Laver.Arith.Sub n m) :
    (level s).sub σ = level (s.sub σ) := by
  simp only [level, Form.ex, Form.sub, okSub, Term.sub, upTerm] <;> rfl

theorem levelLift (s : Term n) : (level s).lift = level s.lift := by
  simp only [Form.lift, levelSub, shiftEq]

theorem levelIntro (f : Proof Γ (tableOK s M)) : Proof Γ (level s) := by
  apply Proof.exI M
  simp only [Form.inst, okSub, unplug, Term.sub]
  exact f

def allLevels (n : Nat) : Form n := .all (level (Laver.Arith.next (var 0)))

theorem raiseLevels (u : Proof Γ (allLevels n)) : Proof (raiseCtx Γ) (allLevels (n+1)) := by
  have k := shiftProof u
  simp only [allLevels, Form.lift, Form.sub, levelSub, Laver.Arith.next, Term.sub] at k
  exact k

theorem levelAt (u : Proof Γ (allLevels n)) (x : Term n) :
    Proof Γ (level (Laver.Arith.next x)) := by
  have k := u.spec x
  simp only [Form.inst, levelSub, Laver.Arith.next, Term.sub] at k
  exact k

theorem testFromLevel (l : Proof Γ (level (Laver.Arith.next x)))
    (f : Proof Γ (tableOK s M)) (b : Proof Γ (.lt x s)) :
    Proof Γ (divisible s M (num 1) x) := by
  let p := tableOK (Laver.Arith.next x.lift) (var 0)
  apply Proof.exE (p := p) l
  simp only [Form.lift, divisibleSub, Term.sub, shiftEq]
  have r := Proof.here p (raiseCtx Γ)
  exact (midpointIff ((shiftLess b).more p) ((raiseOK f).more p) r).fst.mp (firstMid r)

theorem strictColumn (u : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (w : Proof Γ (walk s B s M H)) : Proof Γ (column H s B) := by
  let b := Form.lt (var 0) H.lift
  let p := readF s.lift.lift B.lift.lift (var 1) (var 0)
  have t := ((raiseLevels ((raiseLevels u).more b)).more p)
  have v := ((raiseOK ((raiseOK f).more b)).more p)
  have k := Proof.here p (raiseCtx (b :: raiseCtx Γ))
  exact toColumn w (.gen (.intro (.gen (.intro (testFromLevel (levelAt t (var 0)) v k.fst)))))

end LTF.D.Internal.Exact
