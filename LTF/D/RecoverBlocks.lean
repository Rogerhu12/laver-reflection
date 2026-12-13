import LTF.D.Allocate

/-! Reinsert the eleven numerical readings into the physical column
test. The length stays in the outermost slot across all binders. -/
namespace LTF.D.Internal.Coordinates

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Supply (raise hide)
open LTF.D.Internal.Path (height penultimate)

variable {Γ : Context 22}

def reorder : Laver.Arith.Sub 22 22 := fun i =>
  if i.val = 0 then var 0
  else if i.val = 1 then var 1
  else if i.val = 2 then var 11
  else if i.val = 3 then var 2
  else if i.val = 4 then var 3
  else if i.val = 5 then var 4
  else if i.val = 6 then var 5
  else if i.val = 7 then var 13
  else if i.val = 8 then var 6
  else if i.val = 9 then var 7
  else if i.val = 10 then var 15
  else if i.val = 11 then var 9
  else if i.val = 12 then var 10
  else if i.val = 13 then var 8
  else if i.val = 14 then var 16
  else if i.val = 15 then var 17
  else if i.val = 16 then var 18
  else if i.val = 17 then var 14
  else if i.val = 18 then var 19
  else if i.val = 19 then var 20
  else if i.val = 20 then var 12
  else var 21

def onBlocks : Form 22 :=
  blockTest (var 21) (var 18) (var 17) (var 19) (var 20) (var 16) (var 15)
    (var 14) (var 13) (var 12) (var 11)

theorem getBlocks (h : Proof Γ withSecond) :
    Proof Γ (onBlocks) := by
  have u : Proof Γ ((((((blocks.sub (raise 11 2)).sub (raise 13 1)).sub (raise 14 2)).sub (raise 16 2)).sub (raise 18 2)).sub (raise 20 2)) :=
    h.fst.fst.fst.fst.fst.fst
  simp only [Supply.composed] at u
  exact u

theorem getBase (h : Proof Γ withSecond) :
    Proof Γ (.and (readF (var 18) (var 19) (penultimate (var 21)) (var 10))
      (readF (var 18) (var 19) (height (var 21)) (var 9))) := by
  have u : Proof Γ (((((terminalBase.sub (raise 13 1)).sub (raise 14 2)).sub (raise 16 2)).sub (raise 18 2)).sub (raise 20 2)) :=
    h.fst.fst.fst.fst.fst.snd
  simp only [Supply.composed] at u
  exact u

theorem getTarget (h : Proof Γ withSecond) :
    Proof Γ (readF (var 18) (var 16) (num 0) (var 8)) := by
  have u : Proof Γ ((((terminalTarget.sub (raise 14 2)).sub (raise 16 2)).sub (raise 18 2)).sub (raise 20 2)) :=
    h.fst.fst.fst.fst.snd
  simp only [Supply.composed] at u
  exact u

theorem getLeft (h : Proof Γ withSecond) :
    Proof Γ (.and (readF (var 18) (var 14) (num 0) (var 7))
      (readF (var 18) (var 14) (height (var 21)) (var 6))) := by
  have u : Proof Γ (((terminalLeft.sub (raise 16 2)).sub (raise 18 2)).sub (raise 20 2)) :=
    h.fst.fst.fst.snd
  simp only [Supply.composed] at u
  exact u

theorem getFirst (h : Proof Γ withSecond) :
    Proof Γ (.and (readF (var 18) (var 13) (num 0) (var 5))
      (readF (var 18) (var 13) (height (var 21)) (var 4))) := by
  have u : Proof Γ ((terminalFirst.sub (raise 18 2)).sub (raise 20 2)) :=
    h.fst.fst.snd
  simp only [Supply.composed] at u
  exact u

theorem getRight (h : Proof Γ withSecond) :
    Proof Γ (.and (readF (var 18) (var 12) (num 0) (var 3))
      (readF (var 18) (var 12) (height (var 21)) (var 2))) := by
  have u : Proof Γ (terminalRight.sub (raise 20 2)) :=
    h.fst.snd
  exact u

theorem getSecond (h : Proof Γ withSecond) :
    Proof Γ (.and (readF (var 18) (var 11) (num 0) (var 1))
      (readF (var 18) (var 11) (height (var 21)) (var 0))) := by
  have u : Proof Γ (terminalSecond) :=
    h.snd
  exact u

theorem getTrack (h : Proof Γ withSecond) : Proof Γ ((trajectory fixed).sub reorder) := by
  have c := (getBlocks h).fst
  have b := getBase h
  exact .pair c.fst (.pair (.pair b.fst (.pair b.snd c.snd.fst)) c.snd.snd)

theorem getLeftBand (h : Proof Γ withSecond) :
    Proof Γ ((sourceBand fixed.w markL fixed.w.left).sub reorder) := by
  have c := (getBlocks h).snd.fst
  exact .pair (.pair c.fst (getLeft h)) (.pair (.pair c.snd.fst (getFirst h)) c.snd.snd)

theorem getRightBand (h : Proof Γ withSecond) :
    Proof Γ ((sourceBand fixed.w markR fixed.w.right).sub reorder) := by
  have c := (getBlocks h).snd.snd.fst
  exact .pair (.pair c.fst (getRight h)) (.pair (.pair c.snd.fst (getSecond h)) c.snd.snd)

theorem getJump (h : Proof Γ withSecond) :
    Proof Γ ((fullJump fixed.w markL markR).sub reorder) := by
  have c := (getBlocks h).snd.snd.snd.snd.snd
  have f : Proof Γ (.imp (readF (var 18) (var 14) (num 0) (var 7))
      (fixesF (var 18) (var 17) (var 15) (var 7))) := c.snd.fst.spec (var 7)
  exact .pair c.fst (.pair (f.mp (getLeft h).fst) c.snd.snd)

theorem getSources (h : Proof Γ withSecond) : Proof Γ (sourceColumns.sub reorder) := by
  have c := (getBlocks h).snd.snd.snd
  exact .pair (getLeftBand h) (.pair (getRightBand h)
    (.pair c.fst (.pair c.snd.fst (.pair (getTarget h) (getJump h)))))

theorem reorderLength : Supply.drop 1 21 reorder = raise 1 21 := by
  funext i
  have h : i = 0 := Fin.ext (by omega)
  subst i
  rfl

theorem recoverBlocks : Proof [] (.imp (hide 1 21 withSecond) physicalAtLength) := by
  apply Supply.eliminate 1 21 withSecond physicalAtLength
  apply Proof.intro
  have h := Proof.here withSecond []
  have q : Proof [withSecond] (physical.sub reorder) := .pair (getTrack h) (getSources h)
  have k := Supply.introduce 1 21 physical reorder q
  rw [reorderLength] at k
  exact k

def blockAtLength : Form 1 := hide 1 10 blocks

theorem fromBlocks : Proof [] (.imp blockAtLength physicalAtLength) :=
  (Supply.hideImp 1 10 (p := blocks) (q := hide 11 11 withSecond) collect6).chain recoverBlocks

def blockSentence : Form 0 := .imp ltSentence (.all blockAtLength)

theorem toEdges : PA (.imp blockSentence edgeSentence) := by
  apply Proof.intro
  apply Proof.intro
  apply Proof.gen
  have h := ((Proof.here blockSentence []).more ltSentence).mp (.here _ _)
  exact fromBlocks.closed.mp h.fresh

theorem blockData : PA (.imp blockSentence Supply.dataSentence) :=
  (toEdges.chain reduceEdges).chain toData

theorem blockTrial : PA (.imp blockSentence Supply.supply) := blockData.chain Supply.packTrial
theorem blockWindow : PA (.imp blockSentence Supply.supply3) := blockData.chain Supply.packWindow
theorem blockTriple : PA (.imp blockSentence Supply.supply5) := blockData.chain Supply.packTriple

end LTF.D.Internal.Coordinates
