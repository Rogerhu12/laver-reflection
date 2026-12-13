import LTF.D.CoreColumns

/-! Introduce the two last coordinates of B, the head of T, and
the two endpoints of each of L, U, R and V in this order. -/
namespace LTF.D.Internal.Coordinates

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (hide raise)
open LTF.D.Internal.Path (height penultimate)

theorem edgeSub {n m : Nat} (H s M U V : Term n) (σ : Laver.Arith.Sub n m) :
    (Supply.edge H s M U V).sub σ =
      Supply.edge (H.sub σ) (s.sub σ) (M.sub σ) (U.sub σ) (V.sub σ) := by
  simp only [Supply.edge, Form.ex, Form.and, Form.sub, Block.readSub, familySub,
    Term.sub, upTerm] <;> rfl

def terminalBase : Form 13 :=
  .and (readF (var 9) (var 10) (penultimate (var 12)) (var 1))
    (readF (var 9) (var 10) (height (var 12)) (var 0))

def withBase : Form 13 :=
  .and (blocks.sub (raise 11 2)) terminalBase

theorem takeBaseEndpoints : Proof [] (.imp blocks (hide 11 2 withBase)) := by
  apply keep 11 2 blocks terminalBase
  have v : Proof [blocks] blocks :=
    (Proof.here blocks [])
  exact .intro (baseReads (s := var 7) (k := var 10) (B := var 8)
    v.fst.snd.snd.fst)

def terminalTarget : Form 14 :=
  readF (var 10) (var 8) (num 0) (var 0)

def withTarget : Form 14 :=
  .and (withBase.sub (raise 13 1)) terminalTarget

theorem takeTargetEndpoints : Proof [] (.imp withBase (hide 13 1 withTarget)) := by
  apply keep 13 1 withBase terminalTarget
  have v : Proof [withBase] (blocks.sub (raise 11 2)) :=
    (Proof.here withBase []).fst
  have t := v.snd.snd.fst.snd.snd.snd
  rw [edgeSub] at t
  exact .intro (targetRead (s := var 9) (H := height (var 12)) (M := var 8)
    (U := var 2) (V := var 7) t)

def terminalLeft : Form 16 :=
  .and (readF (var 12) (var 8) (num 0) (var 1))
    (readF (var 12) (var 8) (height (var 15)) (var 0))

def withLeft : Form 16 :=
  .and (withTarget.sub (raise 14 2)) terminalLeft

theorem takeLeftEndpoints : Proof [] (.imp withTarget (hide 14 2 withLeft)) := by
  apply keep 14 2 withTarget terminalLeft
  have v : Proof [withTarget] ((blocks.sub (raise 11 2)).sub (raise 13 1)) :=
    (Proof.here withTarget []).fst.fst
  simp only [Supply.composed] at v
  have t := v.snd.fst.snd.snd.fst
  rw [edgeSub] at t
  exact .intro (endReads (s := var 10) (H := height (var 13)) (M := var 9)
    (U := var 6) (V := var 5) t)

def terminalFirst : Form 18 :=
  .and (readF (var 14) (var 9) (num 0) (var 1))
    (readF (var 14) (var 9) (height (var 17)) (var 0))

def withFirst : Form 18 :=
  .and (withLeft.sub (raise 16 2)) terminalFirst

theorem takeFirstEndpoints : Proof [] (.imp withLeft (hide 16 2 withFirst)) := by
  apply keep 16 2 withLeft terminalFirst
  have v : Proof [withLeft] (((blocks.sub (raise 11 2)).sub (raise 13 1)).sub (raise 14 2)) :=
    (Proof.here withLeft []).fst.fst.fst
  simp only [Supply.composed] at v
  have t := v.snd.fst.snd.snd.snd
  rw [edgeSub] at t
  exact .intro (endReads (s := var 12) (H := height (var 15)) (M := var 11)
    (U := var 7) (V := var 10) t)

def terminalRight : Form 20 :=
  .and (readF (var 16) (var 10) (num 0) (var 1))
    (readF (var 16) (var 10) (height (var 19)) (var 0))

def withRight : Form 20 :=
  .and (withFirst.sub (raise 18 2)) terminalRight

theorem takeRightEndpoints : Proof [] (.imp withFirst (hide 18 2 withRight)) := by
  apply keep 18 2 withFirst terminalRight
  have v : Proof [withFirst] ((((blocks.sub (raise 11 2)).sub (raise 13 1)).sub (raise 14 2)).sub (raise 16 2)) :=
    (Proof.here withFirst []).fst.fst.fst.fst
  simp only [Supply.composed] at v
  have t := v.snd.snd.fst.snd.snd.fst
  rw [edgeSub] at t
  exact .intro (endReads (s := var 14) (H := height (var 17)) (M := var 13)
    (U := var 8) (V := var 7) t)

def terminalSecond : Form 22 :=
  .and (readF (var 18) (var 11) (num 0) (var 1))
    (readF (var 18) (var 11) (height (var 21)) (var 0))

def withSecond : Form 22 :=
  .and (withRight.sub (raise 20 2)) terminalSecond

theorem takeSecondEndpoints : Proof [] (.imp withRight (hide 20 2 withSecond)) := by
  apply keep 20 2 withRight terminalSecond
  have v : Proof [withRight] (((((blocks.sub (raise 11 2)).sub (raise 13 1)).sub (raise 14 2)).sub (raise 16 2)).sub (raise 18 2)) :=
    (Proof.here withRight []).fst.fst.fst.fst.fst
  simp only [Supply.composed] at v
  have t := v.snd.snd.fst.snd.snd.snd
  rw [edgeSub] at t
  exact .intro (endReads (s := var 16) (H := height (var 19)) (M := var 15)
    (U := var 9) (V := var 14) t)

theorem collect1 : Proof [] (.imp blocks (hide 11 2 withBase)) :=
  takeBaseEndpoints

theorem collect2 : Proof [] (.imp blocks (hide 11 3 withTarget)) :=
  collect1.chain (Supply.hideImp 11 2 (p := withBase) (q := hide 13 1 withTarget) takeTargetEndpoints)

theorem collect3 : Proof [] (.imp blocks (hide 11 5 withLeft)) :=
  collect2.chain (Supply.hideImp 11 3 (p := withTarget) (q := hide 14 2 withLeft) takeLeftEndpoints)

theorem collect4 : Proof [] (.imp blocks (hide 11 7 withFirst)) :=
  collect3.chain (Supply.hideImp 11 5 (p := withLeft) (q := hide 16 2 withFirst) takeFirstEndpoints)

theorem collect5 : Proof [] (.imp blocks (hide 11 9 withRight)) :=
  collect4.chain (Supply.hideImp 11 7 (p := withFirst) (q := hide 18 2 withRight) takeRightEndpoints)

theorem collect6 : Proof [] (.imp blocks (hide 11 11 withSecond)) :=
  collect5.chain (Supply.hideImp 11 9 (p := withRight) (q := hide 20 2 withSecond) takeSecondEndpoints)

end LTF.D.Internal.Coordinates
