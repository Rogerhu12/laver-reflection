import LTF.D.Projection

namespace LTF.D.Internal.Projection

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Step
variable {n : Nat} {Γ : Context n} {t : Tables n} {a b x : Address n}

theorem productLift (t : Tables n) (a b : Address n) :
    (product t a b).lift = product t.lift a.lift b.lift := by
  simp only [Form.lift, productSub, tableShift, addressShift]

theorem columnLift (t : Tables n) (a : Address n) (B : Term n) :
    (column t a B).lift = column t.lift a.lift B.lift := by
  simp only [Form.lift, columnSub, tableShift, addressShift, shiftEq]

theorem shiftLink (h : Proof Γ (link t a)) : Proof (raiseCtx Γ) (link t.lift a.lift) := by
  have k := shiftProof h
  simp only [Form.lift, linkSub, tableShift, addressShift] at k
  exact k

theorem shiftCells (h : Proof Γ (cells t a b x)) :
    Proof (raiseCtx Γ) (cells t.lift a.lift b.lift x.lift) := by
  have k := shiftProof h
  simp only [Form.lift, cellsSub, tableShift, addressShift] at k
  exact k

theorem giveProduct (h : Proof Γ (cells t a b x)) : Proof Γ (product t a b) := by
  apply Proof.exI x.lo
  simp only [Form.inst, upperSub, tablePlug, addressPlug, Term.sub]
  apply Proof.exI x.hi
  simp only [Form.inst, cellsSub, tablePlug, addressPlug]
  simp only [Address.sub, Term.sub, unplug]
  exact h

theorem giveColumn (r : Proof Γ (link t b)) (h : Proof Γ (product t a b)) :
    Proof Γ (column t a b.hi) := by
  apply Proof.exI b.lo
  simp only [Form.inst, locatedSub, tablePlug, addressPlug]
  simp only [Address.sub, Term.sub, unplug]
  exact .pair r h

theorem changeColumn {u v B : Term n}
    (h : Proof Γ (product t a ⟨u,B⟩)) (e : Proof Γ (.eq u v)) :
    Proof Γ (product t a ⟨v,B⟩) := by
  have k := Proof.replace (product t.lift a.lift ⟨var 0,B.lift⟩) e
  simp only [Form.inst, productSub, tablePlug, addressPlug] at k
  simp only [Address.sub, Term.sub, unplug] at k
  exact k h

theorem readColumn (r : Proof Γ (link t b)) (h : Proof Γ (column t a b.hi)) :
    Proof Γ (product t a b) := by
  let p := located t.lift a.lift ⟨var 0,b.hi.lift⟩
  apply Proof.exE (p := p) h
  have k := Proof.here p (raiseCtx Γ)
  have e := residueUnique k.fst.fst ((shiftLess r.fst).more p) k.fst.snd.snd
    ((raiseResidue r.snd.snd).more p)
  rw [productLift]
  exact changeColumn (t := t.lift) (a := a.lift) (u := var 0) (v := b.lo.lift)
    (B := b.hi.lift) k.snd e

theorem firstFromLow {u : Term n} (g : Proof Γ (ground t)) (r : Proof Γ (link t a))
    (c : Proof Γ (datum t.d t.M a.lo (num 1) u)) :
    Proof Γ (product t a one) := by
  let p := datum t.D.lift t.N.lift a.hi.lift (num 1) (var 0)
  apply Proof.exE (p := p) (firstGrowth g.snd.fst g.snd.snd.snd.fst r.snd.fst)
  have k := Proof.here p (raiseCtx Γ)
  have f := (shiftGround g).more p
  have s := (shiftLink r).more p
  have l := (datumLift c).more p
  have y := projectOne f.fst f.snd.fst f.snd.snd.fst f.snd.snd.snd.snd s.fst s.snd.fst
    l.fst l.snd.fst k.snd.fst s.snd.snd
  rw [productLift]
  exact giveProduct (x := ⟨u.lift,var 0⟩)
    (.pair (.pair l.fst (.pair k.fst y)) (.pair l.snd.fst k.snd.fst))

theorem firstPair (g : Proof Γ (ground t)) (r : Proof Γ (link t a)) :
    Proof Γ (product t a one) := by
  let p := datum t.d.lift t.M.lift a.lo.lift (num 1) (var 0)
  apply Proof.exE (p := p) (firstGrowth g.fst g.snd.snd.fst r.fst)
  rw [productLift]
  exact firstFromLow (u := var 0) ((shiftGround g).more p) ((shiftLink r).more p) (.here p _)

theorem startColumn (g : Proof Γ (ground t)) (r : Proof Γ (link t a)) :
    Proof Γ (column t a (num 1)) :=
  giveColumn (b := one) (.pair g.snd.snd.fst (.pair g.snd.snd.snd.fst (sameResidue _ _)))
    (firstPair g r)

theorem rowUse (h : Proof Γ (row t a.hi)) (r : Proof Γ (link t a)) :
    Proof Γ (stripe t a) := by
  have k := h.spec a.lo
  simp only [Form.inst, Form.sub, linkSub, stripeSub, tablePlug] at k
  simp only [Address.sub, Term.sub, unplug] at k
  exact k.mp r

theorem stripeUse (h : Proof Γ (stripe t a)) (r : Proof Γ (link t b)) :
    Proof Γ (product t a b) := by
  have k := specializeBelow h r.snd.fst
  simp only [Form.inst, columnSub, tablePlug, addressPlug, Term.sub] at k
  exact readColumn r k

theorem useHigher (f : Proof Γ (frame t a)) (r : Proof Γ (link t x))
    (k : Proof Γ (.lt a.hi x.hi)) (s : Proof Γ (link t b)) : Proof Γ (product t x b) := by
  have v : Proof Γ (above t.D a.hi (row t.lift (var 0))) := f.snd.snd
  have w := specializeBelow v r.snd.fst
  simp only [Form.inst, Form.sub, rowSub, tablePlug, Term.sub, unplug] at w
  exact stripeUse (rowUse (w.mp k) r) s

end LTF.D.Internal.Projection
