import LTF.D.MonotoneAction
import LTF.D.WitnessRows

/-! A common row action on every digit preserves strict column order. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var)
open LTF.D.Internal.Supply (tableOK column)
open LTF.D.Internal.Coordinates (transport columnEq shiftColumn adjacentLt
  pairAt second pairSub secondSub withWitness)

variable {n : Nat} {Γ : Context n} {H s M a U V i x y : Term n}

private structure ColumnMapData (Γ : Context n) (H s M a U i : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  row : Proof Γ (.lt a (two s))
  source : Proof Γ (column H s U)
  bound : Proof Γ (.lt i H)

private theorem ColumnMapData.under (d : ColumnMapData Γ H s M a U i) (p : Form (n+1)) :
    ColumnMapData (p :: raiseCtx Γ) H.lift s.lift M.lift a.lift U.lift i.lift :=
  ⟨(raiseLevels d.levels).more p, (Path.raiseOK d.table).more p,
    (shiftLess d.row).more p, (shiftColumn d.source).more p, (shiftLess d.bound).more p⟩

private theorem mapTail (d : ColumnMapData Γ H s M a U i)
    (l : Proof Γ (readF s U i x)) (r : Proof Γ (readF s V i y))
    (k : Proof Γ (actionF s M a x y))
    (h : Proof Γ (hitF s M a U V (Laver.Arith.next i))) :
    Proof Γ (second s V i y) := by
  let j := Laver.Arith.next i.lift.lift
  let p := Form.and (readF s.lift.lift U.lift.lift j (var 1))
    (.and (readF s.lift.lift V.lift.lift j (var 0))
      (actionF s.lift.lift M.lift.lift a.lift.lift (var 1) (var 0)))
  let q := Form.ex p
  apply Proof.exE (p := q) h
  simp only [Form.lift, secondSub, shiftEq]
  apply withWitness (p := p) (Proof.here q (raiseCtx Γ))
  have e := (d.under q).under p
  have w := Proof.here p (raiseCtx (q :: raiseCtx Γ))
  have lt := adjacentLt e.source e.bound ((shiftRead ((shiftRead l).more q)).more p) w.fst
  have b := actionStrict e.levels e.table e.row lt
    ((raiseAction ((raiseAction k).more q)).more p) w.snd.snd
  exact .pair ((shiftRead ((shiftRead r).more q)).more p) (.pair w.snd.fst b)

private theorem mapPair (d : ColumnMapData Γ H s M a U i)
    (l : Proof Γ (hitF s M a U V i))
    (r : Proof Γ (hitF s M a U V (Laver.Arith.next i))) : Proof Γ (pairAt s V i) := by
  let p := Form.and (readF s.lift.lift U.lift.lift i.lift.lift (var 1))
    (.and (readF s.lift.lift V.lift.lift i.lift.lift (var 0))
      (actionF s.lift.lift M.lift.lift a.lift.lift (var 1) (var 0)))
  let q := Form.ex p
  apply Proof.exE (p := q) l
  simp only [Form.lift, pairSub, shiftEq]
  apply withWitness (p := p) (Proof.here q (raiseCtx Γ))
  have w := Proof.here p (raiseCtx (q :: raiseCtx Γ))
  exact mapTail ((d.under q).under p) w.fst w.snd.fst w.snd.snd
    ((raiseHit ((raiseHit r).more q)).more p)

theorem mapColumn (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (u : Proof Γ (column H s U))
    (tr : Proof Γ (transport H s M a U V)) : Proof Γ (column H s V) := by
  rw [columnEq]
  let p := Form.lt (var 0) H.lift
  have b := Proof.here p (raiseCtx Γ)
  have d : ColumnMapData (p :: raiseCtx Γ) H.lift s.lift M.lift a.lift U.lift (var 0) :=
    ⟨(raiseLevels levels).more p, (Path.raiseOK f).more p, (shiftLess ha).more p,
      (shiftColumn u).more p, b⟩
  have k := (raiseTransport tr).more p
  exact .gen (.intro (mapPair d (hitAt k (ltTrans b (selfNext _)))
    (hitAt k (Step.nextInside b (selfNext _)))))

end LTF.D.Internal.Exact
