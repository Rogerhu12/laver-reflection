import LTF.D.ModularAction

/-! In PA, replacing an input of valuation x by the canonical input
2^x preserves the exact valuation of an unsaturated entry in either
direction. We never require the action graph to be total. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num add)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C raiseEntry)
open LTF.D.Internal.Projection (powerLt)
variable {n : Nat} {Γ : Context n} {s M a x u v z w y : Term n}

theorem raiseValue (h : Proof Γ (valueF s x u)) :
    Proof (raiseCtx Γ) (valueF s.lift x.lift u.lift) := by
  have k := shiftProof h
  rw [liftValue] at k
  exact k

theorem raiseAction (h : Proof Γ (actionF s M a x y)) :
    Proof (raiseCtx Γ) (actionF s.lift M.lift a.lift x.lift y.lift) := by
  have k := shiftProof h
  rw [Coordinates.actionLift] at k
  exact k

theorem powerValue (h : Proof Γ (.lt x s)) : Proof Γ (valueF s x (two x)) :=
  residueValue h (Step.sameResidue _ _)

theorem carryPositive (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (p : Inputs Γ s M a x u v z w) (b : Proof Γ (.lt y s))
    (h : Proof Γ (.lt (num 0) y)) (d : Proof Γ (dividesF (two y) z)) :
    Proof Γ (dividesF (two y) w) := by
  let c := Form.eq y.lift (add (num 0) (Laver.Arith.next (var 0)))
  apply Proof.exE (p := c) ((Proof.base (.ldef (num 0) y)).fst.mp h)
  rw [divLift]
  have e := tr (Proof.here c (raiseCtx Γ)) (zeroPlus (Laver.Arith.next (var 0)))
  have l := leftLt (sym e) ((shiftLess b).more c)
  have a := ltTrans (selfNext _) l
  have k := lowerPower ((Step.raiseDvd d).more c)
    (noReverseSucc (rightLt (selfNext _) (sym e)))
  have t := carryPower ((raiseLevels levels).more c) ((Path.raiseOK f).more c)
    (p.under c) a k
  exact lowerPower t (.negI (rightLt (.here _ _) (e.more _)) (noSelf _))

theorem carry (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (p : Inputs Γ s M a x u v z w) (b : Proof Γ (.lt y s))
    (d : Proof Γ (dividesF (two y) z)) : Proof Γ (dividesF (two y) w) := by
  let t := Form.lt (num 0) y
  apply Step.byCases t (.neg t) _ (.intro (.here _ _))
  · exact .intro (carryPositive (levels.more t) (f.more t) (p.more t)
      (b.more t) (Proof.here t Γ) (d.more t))
  · exact .intro (lowerPower (unitDivisor w) (.here _ _))

theorem carryValue (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (p : Inputs Γ s M a x u v z w) (h : Proof Γ (valueF s x v))
    (k : Proof Γ (valueF s y z)) : Proof Γ (valueF s y w) := by
  have q : Inputs Γ s M a x v u w z :=
    ⟨p.row, p.right, p.left, h, p.val.snd.fst, p.second, p.first⟩
  let t := dividesF (two (Laver.Arith.next y)) w
  have e := carryPower (levels.more t) (f.more t) (q.more t) (k.fst.more t) (.here _ _)
  exact .pair k.fst (.pair (carry levels f p k.fst k.snd.fst) (.negI e (k.snd.snd.more t)))

theorem actionEntry (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hu : Proof Γ (.lt u (two s)))
    (h : Proof Γ (valueF s x u)) (c : Proof Γ (C (two s) M a u z))
    (r : Proof Γ (actionF s M a x y)) : Proof Γ (valueF s y z) := by
  let t := Form.and (C (two s.lift) M.lift a.lift (two x.lift) (var 0))
    (valueF s.lift y.lift (var 0))
  apply Proof.exE (p := t) r.snd
  rw [liftValue]
  have k := Proof.here t (raiseCtx Γ)
  have v := (raiseValue h).more t
  exact carryValue ((raiseLevels levels).more t) ((Path.raiseOK f).more t)
    ⟨(shiftLess ha).more t, powerLt v.fst, (shiftLess hu).more t,
      powerValue v.fst, v.snd.fst, k.fst, (raiseEntry c).more t⟩ v k.snd

theorem entryToAction (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hu : Proof Γ (.lt u (two s)))
    (h : Proof Γ (valueF s x u)) (c : Proof Γ (C (two s) M a u z))
    (r : Proof Γ (valueF s y z)) : Proof Γ (actionF s M a x y) := by
  let t := Step.datum (two s.lift) M.lift a.lift (two x.lift) (var 0)
  have l := Step.findEntry f.snd.snd.snd f.snd.fst ha (powerLt h.fst)
  have k := Proof.here t (raiseCtx Γ)
  have b := (raiseValue h).more t
  have v := powerValue b.fst
  have e := carryValue ((raiseLevels levels).more t) ((Path.raiseOK f).more t)
    ⟨(shiftLess ha).more t, (shiftLess hu).more t, powerLt b.fst, b,
      v.snd.fst, (raiseEntry c).more t, k.snd.fst⟩ v ((raiseValue r).more t)
  exact .pair h.fst (Coordinates.withWitness (p := t) l (.pair k.snd.fst e))

theorem actSpec (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hu : Proof Γ (.lt u (two s)))
    (h : Proof Γ (valueF s x u)) (c : Proof Γ (C (two s) M a u z)) (y : Term n) :
    Proof Γ (.iff (valueF s y z) (actionF s M a x y)) :=
  .pair (.intro (entryToAction (levels.more _) (f.more _) (ha.more _) (hu.more _)
    (h.more _) (c.more _) (.here _ _)))
    (.intro (actionEntry (levels.more _) (f.more _) (ha.more _) (hu.more _)
      (h.more _) (c.more _) (.here _ _)))

end LTF.D.Internal.Exact
