import LTF.D.ActionValue
import LTF.D.FixedBelow
import LTF.D.DistinctInputs

/-! Strict order on realized outputs of a row action. At a supposed
common output z both inputs still lie in the table of level z+1.
Their projected entries would coincide at the nonzero midpoint. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C raiseEntry sameResidue)
open LTF.D.Internal.Projection (environment ground link shiftGround powerLt)
variable {n : Nat} {Γ : Context n} {s M N a x w y z u v i : Term n}

private theorem midpointRepeat (p : Inputs Γ s M a x (two x) (two w) u v)
    (h : Proof Γ (.lt x w)) (b : Proof Γ (.lt w (Laver.Arith.next z)))
    (l : Proof Γ (valueF s z u)) (r : Proof Γ (valueF s z v))
    (g : Proof Γ (ground (environment (Laver.Arith.next z) s N M)))
    (k : Proof Γ (link (environment (Laver.Arith.next z) s N M) ⟨i,a⟩)) :
    Proof Γ (.eq (two z) (num 0)) := by
  let t := environment (Laver.Arith.next z) s N M
  have c : Proof Γ (link t ⟨two x,two x⟩) :=
    .pair (powerLt (ltTrans h b)) (.pair p.left (sameResidue _ _))
  have d : Proof Γ (link t ⟨two w,two w⟩) :=
    .pair (powerLt b) (.pair p.right (sameResidue _ _))
  have f : Proof Γ (Step.active (two (Laver.Arith.next z)) N i) :=
    .pair g.fst (.pair g.snd.snd.fst k.fst)
  exact Step.distinctPowers f h b (Projection.midpointCell g k c p.first l)
    (Projection.midpointCell g k d p.second r)

private theorem midpointAtLevel (p : Inputs Γ s M a x (two x) (two w) u v)
    (h : Proof Γ (.lt x w)) (b : Proof Γ (.lt w (Laver.Arith.next z)))
    (l : Proof Γ (valueF s z u)) (r : Proof Γ (valueF s z v))
    (g : Proof Γ (ground (environment (Laver.Arith.next z) s N M))) :
    Proof Γ (.eq (two z) (num 0)) := by
  let q := remAt z a
  apply Proof.exE (p := q) (representative (powPos (Laver.Arith.next z)) a)
  simp only [Form.lift, Form.sub, shiftEq]
  have m := Proof.here q (raiseCtx Γ)
  exact midpointRepeat (i := var 0) (N := N.lift) (w := w.lift) (z := z.lift)
    (p.under q) ((shiftLess h).more q) ((shiftLess b).more q)
    ((raiseValue l).more q) ((raiseValue r).more q) ((shiftGround g).more q)
    (.pair m.fst (.pair ((shiftLess p.row).more q) m.snd))

private theorem sameOutput (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (p : Inputs Γ s M a x (two x) (two w) u v)
    (h : Proof Γ (.lt x w)) (b : Proof Γ (.lt w (Laver.Arith.next z)))
    (l : Proof Γ (valueF s z u)) (r : Proof Γ (valueF s z v)) :
    Proof Γ (.eq (two z) (num 0)) := by
  let q := tableOK (Laver.Arith.next z.lift) (var 0)
  apply Proof.exE (p := q) (levelAt levels z)
  simp only [Form.lift, Form.sub, shiftEq]
  have g := atLevels ((shiftLess r.fst).more q) ((Path.raiseOK f).more q) (Proof.here q _)
  exact midpointAtLevel (N := var 0) (w := w.lift) (z := z.lift) (p.under q)
    ((shiftLess h).more q) ((shiftLess b).more q)
    ((raiseValue l).more q) ((raiseValue r).more q) g

private theorem strictValues (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (p : Inputs Γ s M a x (two x) (two w) u v)
    (h : Proof Γ (.lt x w)) (b : Proof Γ (.lt w (Laver.Arith.next z)))
    (l : Proof Γ (valueF s y u)) (r : Proof Γ (valueF s z v)) :
    Proof Γ (.lt y z) := by
  let t := Form.lt z y
  have d := higher (Proof.here t Γ) (l.more t)
  have high := carryPower (levels.more t) (f.more t) (p.more t) (r.fst.more t) d
  have no : Proof Γ (.neg t) := .negI high (r.snd.snd.more t)
  let q := Form.neg (.lt y z)
  have e := antisymmGap y z (Proof.here q Γ) (no.more q)
  have k := Proof.replace (valueF s.lift (var 0) u.lift) e
  simp only [Form.inst, Projection.valueSub, Term.sub, unplug] at k
  have bad := sameOutput (levels.more q) (f.more q) (p.more q) (h.more q)
    (b.more q) (k (l.more q)) (r.more q)
  exact .reductio bad (Step.positiveNe (powPos z))

private theorem strictAfterFirst (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (h : Proof Γ (.lt x w))
    (b : Proof Γ (.lt w (Laver.Arith.next z))) (c : Proof Γ (C (two s) M a (two x) u))
    (l : Proof Γ (valueF s y u)) (r : Proof Γ (actionF s M a w z)) :
    Proof Γ (.lt y z) := by
  let q := Form.and (C (two s.lift) M.lift a.lift (two w.lift) (var 0))
    (valueF s.lift z.lift (var 0))
  apply Proof.exE (p := q) r.snd
  simp only [Form.lift, Form.sub, shiftEq]
  have k := Proof.here q (raiseCtx Γ)
  have hw := (shiftLess r.fst).more q
  have hx := (shiftLess h).more q
  have lo := ltTrans hx hw
  have pair : Inputs (q :: raiseCtx Γ) s.lift M.lift a.lift x.lift
      (two x.lift) (two w.lift) u.lift (var 0) :=
    ⟨(shiftLess ha).more q, powerLt lo, powerLt hw, powerValue lo,
      Projection.powerDvd hx, (raiseEntry c).more q, k.fst⟩
  exact strictValues ((raiseLevels levels).more q) ((Path.raiseOK f).more q)
    pair hx ((shiftLess b).more q) ((raiseValue l).more q) k.snd

theorem actionStrict (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (h : Proof Γ (.lt x w))
    (l : Proof Γ (actionF s M a x y)) (r : Proof Γ (actionF s M a w z)) :
    Proof Γ (.lt y z) := by
  have le := nondecreasing levels f ha r
  have b : Proof Γ (.lt w (Laver.Arith.next z)) :=
    ltOfNotGt (selfNext w) (.negI ((cancelSuccLt z w).closed.mp (.here _ _)) (le.more _))
  let q := Form.and (C (two s.lift) M.lift a.lift (two x.lift) (var 0))
    (valueF s.lift y.lift (var 0))
  apply Proof.exE (p := q) l.snd
  simp only [Form.lift, Form.sub, shiftEq]
  have k := Proof.here q (raiseCtx Γ)
  exact strictAfterFirst ((raiseLevels levels).more q) ((Path.raiseOK f).more q)
    ((shiftLess ha).more q) ((shiftLess h).more q) ((shiftLess b).more q)
    k.fst k.snd ((raiseAction r).more q)

end LTF.D.Internal.Exact
