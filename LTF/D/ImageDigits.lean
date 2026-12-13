import LTF.D.MapColumn
import LTF.D.ColumnOrder
import LTF.D.ActionDomain
import LTF.D.IntervalAction
import LTF.D.DigitCollection
import LTF.D.FromEdges

/-! An action realized at the top of a column is realized at every
digit through that top. The output and index occupy slots 0 and 1 in
the relation passed to finite collection. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var)
open LTF.D.Internal.Supply (tableOK column)
open LTF.D.Internal.Coordinates (actionSub actionLift actCongr readAt reindex shiftColumn withWitness)
open LTF.D.Internal.Block (readSub indexed raiseRel totalDigits)

variable {n m : Nat} {Γ : Context n} {s H M a U V i w x y z : Term n}

def imageAt (s M a U i z : Term n) : Form n :=
  .ex (.and (readF s.lift U.lift i.lift (var 0))
    (actionF s.lift M.lift a.lift (var 0) z.lift))

def imageRel (s M a U : Term n) : Form (n+2) :=
  imageAt s.lift.lift M.lift.lift a.lift.lift U.lift.lift (var 1) (var 0)

theorem imageAtSub (s M a U i z : Term n) (σ : Laver.Arith.Sub n m) :
    (imageAt s M a U i z).sub σ =
      imageAt (s.sub σ) (M.sub σ) (a.sub σ) (U.sub σ) (i.sub σ) (z.sub σ) := by
  simp only [imageAt, Form.ex, Form.and, Form.sub, readSub, actionSub, upTerm, Term.sub] <;> rfl

theorem imageAtLift (s M a U i z : Term n) :
    (imageAt s M a U i z).lift = imageAt s.lift M.lift a.lift U.lift i.lift z.lift := by
  simp only [Form.lift, imageAtSub, shiftEq]

theorem imageRelSub (s M a U : Term n) (σ : Laver.Arith.Sub n m) :
    (imageRel s M a U).sub σ.up.up = imageRel (s.sub σ) (M.sub σ) (a.sub σ) (U.sub σ) := by
  simp only [imageRel, imageAtSub, upTerm, Term.sub] <;> rfl

theorem imageRelLift (s M a U : Term n) :
    raiseRel (imageRel s M a U) = imageRel s.lift M.lift a.lift U.lift := by
  simp only [raiseRel, imageRelSub, shiftEq]

theorem imageIndexed (s M a U i : Term n) :
    indexed (imageRel s M a U) i = imageAt s.lift M.lift a.lift U.lift i.lift (var 0) := by
  simp only [indexed, imageRel, imageAtSub, Term.sub, upTerm, unplug] <;> rfl

theorem putImageAt (r : Proof Γ (readF s U i w)) (h : Proof Γ (actionF s M a w z)) :
    Proof Γ (imageAt s M a U i z) := by
  apply Proof.exI w
  simp only [Form.inst, Form.and, Form.sub, readSub, actionSub, Term.sub, unplug]
  exact .pair r h

theorem imageAtRead (h : Proof Γ (imageAt s M a U i z)) (r : Proof Γ (readF s U i w)) :
    Proof Γ (actionF s M a w z) := by
  let p := Form.and (readF s.lift U.lift i.lift (var 0))
    (actionF s.lift M.lift a.lift (var 0) z.lift)
  apply Proof.exE (p := p) h
  rw [actionLift]
  have k := Proof.here p (raiseCtx Γ)
  exact actCongr k.snd (functionalRead _ _ _ _ _ k.fst ((shiftRead r).more p)) (.refl _)

theorem imageAtHit (h : Proof Γ (imageAt s M a U i z)) (r : Proof Γ (readF s V i z)) :
    Proof Γ (hitF s M a U V i) := by
  let p := Form.and (readF s.lift U.lift i.lift (var 0))
    (actionF s.lift M.lift a.lift (var 0) z.lift)
  apply Proof.exE (p := p) h
  rw [hitLift]
  have k := Proof.here p (raiseCtx Γ)
  exact putHit k.fst ((shiftRead r).more p) k.snd

def imageExists (s M a U i : Term n) : Form n :=
  .ex (.and (.lt (var 0) s.lift) (imageAt s.lift M.lift a.lift U.lift i.lift (var 0)))

theorem imageExistsLift (s M a U i : Term n) :
    (imageExists s M a U i).lift = imageExists s.lift M.lift a.lift U.lift i.lift := by
  simp only [imageExists, Form.lift, Form.ex, Form.and, Form.sub, imageAtSub, upTerm,
    Term.sub, shiftEq] <;> rfl

private theorem imageOfBound (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (h : Proof Γ (actionF s M a x y))
    (d : Proof Γ (readF s U i w)) (b : Proof Γ (.neg (.lt x w))) :
    Proof Γ (imageExists s M a U i) := by
  let p := Form.and (actionF s.lift M.lift a.lift w.lift (var 0))
    (.neg (.lt y.lift (var 0)))
  apply withWitness (p := p) (imageBound levels f ha h b)
  have k := Proof.here p (raiseCtx Γ)
  exact .pair (outputLt k.fst) (putImageAt ((shiftRead d).more p) k.fst)

theorem imageBeforeTop (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (u : Proof Γ (column H s U))
    (r : Proof Γ (readF s U H x)) (h : Proof Γ (actionF s M a x y))
    (hi : Proof Γ (.lt i H)) : Proof Γ (imageExists s M a U i) := by
  let p := readF s.lift U.lift i.lift (var 0)
  apply Proof.exE (p := p) (readAt u hi)
  rw [imageExistsLift]
  have k := Proof.here p (raiseCtx Γ)
  have b := columnStrict ((shiftColumn u).more p) ((shiftLess hi).more p)
    (selfNext H.lift) k ((shiftRead r).more p)
  exact imageOfBound ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftLess ha).more p) ((raiseAction h).more p) k (noReverse b)

theorem imageThroughTop (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (u : Proof Γ (column H s U))
    (r : Proof Γ (readF s U H x)) (h : Proof Γ (actionF s M a x y))
    (hi : Proof Γ (.lt i (Laver.Arith.next H))) : Proof Γ (imageExists s M a U i) := by
  let t := Form.lt i H
  apply Step.byCases t (.neg t) _ (.intro (.here _ _))
  · exact .intro (imageBeforeTop (levels.more t) (f.more t) (ha.more t) (u.more t)
      (r.more t) (h.more t) (.here t _))
  · have b : Proof Γ (.neg (.lt H i)) := .negI (hi.more _) (noReverseSucc (.here _ _))
    have e := antisymmGap H i (b.more (.neg t)) (Proof.here (.neg t) Γ)
    have v := reindex (r.more (.neg t)) e
    apply Proof.intro
    apply Proof.exI y
    simp only [Form.inst, Form.and, Form.sub, imageAtSub, Term.sub, unplug]
    exact .pair ((outputLt h).more _) (putImageAt v (h.more _))

theorem imageTotal (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (u : Proof Γ (column H s U))
    (r : Proof Γ (readF s U H x)) (h : Proof Γ (actionF s M a x y)) :
    Proof Γ (totalDigits s (Laver.Arith.next H) (imageRel s M a U)) := by
  let p := Form.lt (var 0) (Laver.Arith.next H.lift)
  exact .gen (.intro (imageThroughTop (i := var 0) ((raiseLevels levels).more p)
    ((Path.raiseOK f).more p) ((shiftLess ha).more p) ((shiftColumn u).more p)
    ((shiftRead r).more p) ((raiseAction h).more p) (Proof.here p _)))

end LTF.D.Internal.Exact
