import LTF.D.Transfer

/-! A common extension of every first-row action at the old level.
The choice of the new table depends only on the old level. -/
namespace LTF.D.Internal.Projection

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (tableOK)

def segment : Form 3 := rowSegment (Laver.Arith.next (var 2)) (var 1) (var 0)

theorem segmentBound : Proof [] (.imp segment (.lt (var 2) (var 1))) := by
  have g := Proof.here segment []
  have k : Proof [segment] (.ex (actionF (var 2) (var 1) (num 1) (var 3) (var 0))) :=
    (g.snd.spec (var 2)).mp (selfNext _)
  exact .intro (.exE k (.fst (.here _ _)))

def previous : Form 6 := tableOK (var 5) (var 2)
def current : Form 6 := tableOK (var 4) (var 3)

def preserve : Form 6 :=
  .imp previous (.imp (actionF (var 5) (var 2) (num 1) (var 1) (var 0))
    (actionF (var 4) (var 3) (num 1) (var 1) (var 0)))

theorem preserveOpen : Proof [] (.imp (.lt (var 5) (var 4)) (.imp current preserve)) := by
  let b := Form.lt (var 5 : Term 6) (var 4)
  let h := (Proof.here b []).more current
  have k := (persistOpen (var 5) (var 4) (var 2) (var 3) (var 1) (var 0)).closed.mp h
  exact .intro (.intro (.intro (((k.more previous).mp (.here _ _)).mp
    ((Proof.here current [b]).more previous))))

def extension : Form 3 :=
  .and segment (.and (.lt (var 2) (var 1)) (.all (.all (.all preserve))))

theorem extendSegment : Proof [] (.imp segment extension) := by
  have h := Proof.here segment []
  have k := segmentBound.closed.mp h
  have lt : Proof (raiseCtx (raiseCtx (raiseCtx [segment]))) (.lt (var 5) (var 4)) :=
    shiftLess (shiftLess (shiftLess k))
  have ok : Proof [segment] (tableOK (var 1) (var 0)) := h.fst
  have lifted := shiftProof (shiftProof (shiftProof ok))
  have g : Proof (raiseCtx (raiseCtx (raiseCtx [segment]))) current := lifted
  have a := (preserveOpen.closed.mp lt).mp g
  exact .intro (.pair h (.pair k (.gen (.gen (.gen a)))))

def extensionSentence : Form 0 := .imp ltSentence (.all (.ex (.ex extension)))

theorem extensionProof : PA extensionSentence := by
  apply Proof.intro
  apply Proof.gen
  have k := ((ltSegment.more ltSentence).mp (.here _ _)).fresh
  exact (mapEx (mapEx extendSegment)).closed.mp k

end LTF.D.Internal.Projection
