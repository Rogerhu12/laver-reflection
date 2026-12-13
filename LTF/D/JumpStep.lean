import LTF.D.JumpRow

/-! Compose the old jump with a power fixing the earlier digits.
On the tail the intermediate reading is inside the orbit, since a
second strictly positive shift still lies at most at its last index. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num add)
open LTF.D.Internal.Supply (column tableOK)
open LTF.D.Internal.Step (composition tailLess)
open LTF.D.Internal.Coordinates (reindex actionLift readAt shiftColumn)
variable {n : Nat} {Γ : Context n} {K s M B H i j a b c t x y z : Term n}

theorem widthIndex (H i j : Term n) :
    Proof Γ (.eq (add j (width H (Laver.Arith.next i)))
      (add (add j (width H i)) (width H i))) :=
  tr (addL j (widthDouble H i)) (sym (assoc j (width H i) (width H i)))

theorem widthMiddle (h : Proof Γ (.lt (add j (width H (Laver.Arith.next i)))
    (Laver.Arith.next K))) : Proof Γ (.lt (add j (width H i)) K) := by
  have u := leftLt (sym (widthIndex H i j)) h
  have l := Block.afterAdd (add j (width H i)) (widthPos (Γ := Γ) H i)
  exact ltOfNotGt l (.negI (u.more _) (noReverseSucc (.here _ _)))

structure JumpStep (Γ : Context n) (K s M B H i a b c t : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  col : Proof Γ (column K s B)
  bound : Proof Γ (.lt (Laver.Arith.next i) K)
  cut : Proof Γ (readF s B (Laver.Arith.next i) t)
  prev : Proof Γ (jumpRow K s M B H i a)
  step : Proof Γ (shiftRow K s M B (Laver.Arith.next i) (width H i) t b)
  comp : Proof Γ (composition (two s) M a b c)

theorem JumpStep.up (d : JumpStep Γ K s M B H i a b c t) :
    JumpStep (raiseCtx Γ) K.lift s.lift M.lift B.lift H.lift i.lift
      a.lift b.lift c.lift t.lift :=
  ⟨raiseLevels d.levels, Path.raiseOK d.table, shiftColumn d.col,
    shiftLess d.bound, shiftRead d.cut, raiseJumpRow d.prev, raiseShiftRow d.step,
    raiseComposition d.comp⟩

theorem JumpStep.more (d : JumpStep Γ K s M B H i a b c t) (p : Form n) :
    JumpStep (p :: Γ) K s M B H i a b c t :=
  ⟨d.levels.more p, d.table.more p, d.col.more p, d.bound.more p, d.cut.more p,
    d.prev.more p, d.step.more p, d.comp.more p⟩

theorem JumpStep.low (d : JumpStep Γ K s M B H i a b c t)
    (l : Proof Γ (.lt j (Laver.Arith.next i)))
    (h : Proof Γ (runInput K s B j (width H j) j x y)) :
    Proof Γ (actionF s M c x y) := by
  have v := columnStrict d.col l (ltTrans d.bound (selfNext K)) h.snd.snd.fst d.cut
  have r := jumpLowAt d.prev.snd.snd l h.snd.fst h.snd.snd.fst h.snd.snd.snd
  exact composeAction d.levels d.table d.prev.fst d.step.fst d.comp
    (fixedRead d.step.snd.fst v) r

theorem JumpStep.point (d : JumpStep Γ K s M B H i a b c t)
    (l : Proof Γ (.lt j (Laver.Arith.next i))) : Proof Γ (jumpPoint K s M B H j c) := by
  let p := runInput K.lift.lift s.lift.lift B.lift.lift j.lift.lift
    (width H.lift.lift j.lift.lift) j.lift.lift (var 1) (var 0)
  exact .gen (.gen (.intro ((d.up.up.more p).low ((shiftLess (shiftLess l)).more p)
    (x := var 1) (y := var 0) (Proof.here p _))))

theorem JumpStep.highRead (d : JumpStep Γ K s M B H i a b c t)
    (h : Proof Γ (runInput K s B (Laver.Arith.next i) (width H (Laver.Arith.next i)) j x y))
    (r : Proof Γ (readF s B (add j (width H i)) z)) : Proof Γ (actionF s M c x y) := by
  let q := width H i
  have m := widthMiddle (H := H) (i := i) (j := j) h.snd.fst
  have l : Proof Γ (.neg (.lt (add j q) i)) :=
    .negI (ltTrans (tailLess (leftLt (addSwap q j) (.here _ _))) (selfNext i)) (h.fst.more _)
  have u := shiftAt d.step.snd.snd h.fst (ltTrans m (selfNext K)) h.snd.snd.fst r
  have e := widthIndex (Γ := Γ) H i j
  have v := shiftAt d.prev.snd.fst l (leftLt (sym e) h.snd.fst) r
    (reindex h.snd.snd.snd e)
  exact composeAction d.levels d.table d.prev.fst d.step.fst d.comp u v

theorem JumpStep.high (d : JumpStep Γ K s M B H i a b c t)
    (h : Proof Γ (runInput K s B (Laver.Arith.next i) (width H (Laver.Arith.next i)) j x y)) :
    Proof Γ (actionF s M c x y) := by
  let p := readF s.lift B.lift (add j.lift (width H.lift i.lift)) (var 0)
  have m := widthMiddle (H := H) (i := i) (j := j) h.snd.fst
  apply Proof.exE (p := p) (readAt d.col m)
  rw [actionLift]
  have k := shiftProof h
  simp only [Form.lift, runInputSub, widthSub, Laver.Arith.next, Term.sub, shiftEq] at k
  exact (d.up.more p).highRead (j := j.lift) (x := x.lift) (y := y.lift) (z := var 0)
    (k.more p) (Proof.here p _)

theorem JumpStep.tailShifts (d : JumpStep Γ K s M B H i a b c t) :
    Proof Γ (shifts K s M B (Laver.Arith.next i) (width H (Laver.Arith.next i)) c) := by
  let N := Laver.Arith.next i.lift.lift.lift
  let p := runInput K.lift.lift.lift s.lift.lift.lift B.lift.lift.lift N
    (width H.lift.lift.lift N) (var 2) (var 1) (var 0)
  exact .gen (.gen (.gen (.intro ((d.up.up.up.more p).high
    (j := var 2) (x := var 1) (y := var 0) (Proof.here p _)))))

theorem JumpStep.result (d : JumpStep Γ K s M B H i a b c t)
    (hc : Proof Γ (.lt c (two s))) :
    Proof Γ (jumpRow K s M B H (Laver.Arith.next i) c) := by
  let p := Form.lt (var 0) (Laver.Arith.next i.lift)
  exact finishJumpRow hc d.tailShifts (.gen (.intro ((d.up.more p).point
    (j := var 0) (Proof.here p _))))

end LTF.D.Internal.Exact
