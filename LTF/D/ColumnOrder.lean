import LTF.D.Top
import LTF.D.EdgeRead

/-! Strict comparisons within a column and across the gap of an edge.
The top address H is allowed on either side. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (column edge)
open LTF.D.Internal.Coordinates (columnEq beforeTop lastRead shiftColumn edgeRest edgeBody front)

variable {n : Nat} {Γ : Context n} {H s M U V i j x y b : Term n}

theorem columnPrefix (u : Proof Γ (column H s U))
    (hj : Proof Γ (.lt j (Laver.Arith.next H))) : Proof Γ (column j s U) := by
  rw [columnEq] at u ⊢
  let p := Form.lt (var 0) j.lift
  have r : Proof Γ (.neg (.lt H j)) := .negI (hj.more _) (noReverseSucc (.here _ _))
  have t := shiftProof r
  simp only [Form.lift, Form.sub, shiftEq] at t
  exact .gen (.intro ((u.fresh.more p).mp (ltOfNotGt (Proof.here p _) (t.more p))))

theorem columnStrict (u : Proof Γ (column H s U)) (hij : Proof Γ (.lt i j))
    (hj : Proof Γ (.lt j (Laver.Arith.next H)))
    (ri : Proof Γ (readF s U i x)) (rj : Proof Γ (readF s U j y)) :
    Proof Γ (.lt x y) :=
  beforeTop (columnPrefix u hj) rj hij ri

theorem columnMono (u : Proof Γ (column H s U)) (hij : Proof Γ (.neg (.lt j i)))
    (hj : Proof Γ (.lt j (Laver.Arith.next H)))
    (ri : Proof Γ (readF s U i x)) (rj : Proof Γ (readF s U j y)) :
    Proof Γ (.neg (.lt y x)) := by
  let bad := Form.lt y x
  let p := Form.lt i j
  have k := Proof.here bad Γ
  have h : Proof (bad :: Γ) (.neg p) :=
    .negI (columnStrict ((u.more bad).more p) (.here p _) ((hj.more bad).more p)
      ((ri.more bad).more p) ((rj.more bad).more p)) (noReverse (k.more p))
  have e := antisymmGap i j h (hij.more bad)
  have t := lastRead (rj.more bad) e (ri.more bad)
  exact .negI (leftLt t k) (irreflexive x)

private theorem beforeTarget (v : Proof Γ (column H s V))
    (hj : Proof Γ (.lt j (Laver.Arith.next H))) (rj : Proof Γ (readF s V j y))
    (f : Proof Γ (front s V b)) : Proof Γ (.lt b y) := by
  let p := Form.and (readF s.lift V.lift (num 0) (var 0)) (.lt b.lift (var 0))
  apply Proof.exE (p := p) f
  simp only [Form.lift, Form.sub, shiftEq]
  have k := Proof.here p (raiseCtx Γ)
  have m := columnMono ((shiftColumn v).more p) (notLtZero j.lift)
    ((shiftLess hj).more p) k.fst ((shiftRead rj).more p)
  exact ltOfNotGt k.snd m

theorem beforeEdge (u : Proof Γ (column H s U)) (v : Proof Γ (column H s V))
    (e : Proof Γ (edge H s M U V)) (hi : Proof Γ (.lt i (Laver.Arith.next H)))
    (hj : Proof Γ (.lt j (Laver.Arith.next H))) (ri : Proof Γ (readF s U i x))
    (rj : Proof Γ (readF s V j y)) : Proof Γ (.lt x y) := by
  let p := edgeRest H.lift s.lift M.lift U.lift V.lift (var 0)
  let q := edgeBody H.lift.lift s.lift.lift M.lift.lift U.lift.lift V.lift.lift (var 1) (var 0)
  apply Proof.exE (p := p) e
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  simp only [Form.lift, Form.sub, shiftEq]
  have k := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  have right := beforeTarget ((shiftColumn ((shiftColumn v).more p)).more q)
    ((shiftLess ((shiftLess hj).more p)).more q)
    ((shiftRead ((shiftRead rj).more p)).more q) k.snd.snd.fst
  have b := (shiftLess ((shiftLess hi).more p)).more q
  have left := columnMono ((shiftColumn ((shiftColumn u).more p)).more q)
    (.negI (b.more _) (noReverseSucc (.here _ _))) (selfNext H.lift.lift)
    ((shiftRead ((shiftRead ri).more p)).more q) k.snd.fst
  exact ((gapLeft x.lift.lift (var 0) y.lift.lift).closed.mp
    ((gapOfNot _ _).closed.mp left)).mp right

end LTF.D.Internal.Exact
