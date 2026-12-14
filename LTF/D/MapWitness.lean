import LTF.D.WitnessRows
import LTF.D.GuardTransfer

/-! Map the prefix families along a common row. In particular, the
row witnessing a prefix is chosen after the prefix length is fixed. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C datum findEntry)
open LTF.D.Internal.Coordinates (transport withWitness)

variable {n : Nat} {Γ : Context n} {H s M x y U V U' V' a b r i : Term n}

theorem mapWitness (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (l : Proof Γ (actionF s M a x y))
    (j : Proof Γ (transport H s M a U U')) (k : Proof Γ (transport H s M a V V'))
    (hi : Proof Γ (.lt i H)) (h : Proof Γ (rowAt s M x U V i b))
    (c : Proof Γ (C (two s) M a b r)) : Proof Γ (rowAt s M y U' V' i r) := by
  have d := productBound f ha h.fst.fst c
  have q := fixLift levels f ha h.fst.fst d c l h.fst.snd
  have t : Proof Γ (transport i s M r U' V') :=
    transferHits levels f ha h.fst.fst c h.snd.fst (transportBefore j hi)
      (transportBefore k hi)
  have g := transferGuard levels f ha h.fst.fst c h.snd.snd
    (hitAt k (ltTrans hi (selfNext H))) (hitAt k (Step.nextInside hi (selfNext H)))
  exact .pair (.pair d q) (.pair t g)

theorem mapWitnessRow (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (l : Proof Γ (actionF s M a x y))
    (j : Proof Γ (transport H s M a U U')) (k : Proof Γ (transport H s M a V V'))
    (hi : Proof Γ (.lt i H)) (h : Proof Γ (rowAt s M x U V i b)) :
    Proof Γ (hasRowAt s M y U' V' i) := by
  let p := datum (two s.lift) M.lift a.lift b.lift (var 0)
  apply withWitness (p := p) (findEntry f.snd.snd.snd f.snd.fst ha h.fst.fst)
  exact mapWitness ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftLess ha).more p) ((raiseAction l).more p) ((raiseTransport j).more p)
    ((raiseTransport k).more p) ((shiftLess hi).more p) ((raiseRowAt h).more p)
    (Proof.here p _).snd.fst

theorem mapAtIndex (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (l : Proof Γ (actionF s M a x y))
    (j : Proof Γ (transport H s M a U U')) (k : Proof Γ (transport H s M a V V'))
    (hi : Proof Γ (.lt i H)) (h : Proof Γ (hasRowAt s M x U V i)) :
    Proof Γ (hasRowAt s M y U' V' i) := by
  let p := rowAt s.lift M.lift x.lift U.lift V.lift i.lift (var 0)
  apply Proof.exE (p := p) h
  rw [hasRowLift]
  exact mapWitnessRow (b := var 0) ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftLess ha).more p) ((raiseAction l).more p) ((raiseTransport j).more p)
    ((raiseTransport k).more p) ((shiftLess hi).more p) (Proof.here p _)

theorem mapFamily (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (l : Proof Γ (actionF s M a x y))
    (j : Proof Γ (transport H s M a U U')) (k : Proof Γ (transport H s M a V V'))
    (h : Proof Γ (witnessesF H s M x U V)) : Proof Γ (witnessesF H s M y U' V') := by
  rw [rowsEq] at h ⊢
  let p := Form.lt (var 0) H.lift
  exact .gen (.intro (mapAtIndex ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftLess ha).more p) ((raiseAction l).more p) ((raiseTransport j).more p)
    ((raiseTransport k).more p) (Proof.here p _) ((h.fresh.more p).mp (.here _ _))))

end LTF.D.Internal.Exact
