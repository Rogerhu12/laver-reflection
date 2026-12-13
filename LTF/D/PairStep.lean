import LTF.D.PairRead

/-! Propagate paired readings through one simultaneous recursion step. -/
namespace LTF.D.Internal.Projection

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Step
variable {n : Nat} {Γ : Context n} {t : Tables n} {a b x u v w : Address n}

theorem rightIdentifies {d M a b x u v w : Term n}
    (h : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d))
    (ha : Proof Γ (.lt a d)) (hb : Proof Γ (.lt b d))
    (cx : Proof Γ (C d M a b x)) (cu : Proof Γ (C d M a (num 1) u))
    (cv : Proof Γ (C d M b (num 1) v)) (cw : Proof Γ (C d M x u w)) :
    Proof Γ (C d M a v w) := by
  have r := (dynamicStep d M a b x u v).closed.mp h
  have z := (r.mp (.pair ha (.pair hb hd))).mp (.pair cv (.pair cx cu))
  let p := Form.and (.lt (var 0) d.lift)
    (.and (C d.lift M.lift a.lift v.lift (var 0)) (C d.lift M.lift x.lift u.lift (var 0)))
  apply Proof.exE (p := p) z
  have k := Proof.here p (raiseCtx Γ)
  have e := ((entryProof d.lift M.lift x.lift u.lift (var 0) w.lift).closed.mp
    k.snd.snd).mp ((raiseEntry cw).more p)
  rw [entryLift]
  exact moveEntry k.snd.fst e

theorem zeroProduct (g : Proof Γ (ground t)) (r : Proof Γ (link t x))
    (s : Proof Γ (link t u)) (z : Proof Γ (.eq x.hi (num 0))) :
    Proof Γ (product t x u) := by
  have e := residueUnique r.fst (zeroInside g.snd.snd.fst)
    (largeCongr r.snd.snd z) (sameResidue _ _)
  have l := identityEntry g.fst g.snd.snd.fst s.fst
  have h := identityEntry g.snd.fst g.snd.snd.snd.fst s.snd.fst
  exact giveProduct (x := u) (.pair s (.pair (moveRow l (sym e)) (moveRow h (sym z))))

theorem nextProduct (f : Proof Γ (frame t a)) (r : Proof Γ (link t b))
    (c : Proof Γ (cells t a b x)) (s : Proof Γ (link t u)) :
    Proof Γ (product t x u) := by
  let z := Form.eq x.hi (num 0)
  have g := f.fst
  have h := tableRise g.snd.fst g.snd.snd.snd.fst f.snd.fst.snd.fst r.snd.fst c.snd.snd
  apply byCases z (.neg z) _ (.intro (.here _ _))
  · exact .intro (zeroProduct (g.more z) (c.fst.more z) (s.more z) (.here _ _))
  · have k := (h.more (.neg z)).mp (.here _ _)
    exact .intro (useHigher (f.more _) (c.fst.more _) k (s.more _))

def inputs (t : Tables n) (a b x u v : Address n) : Form n :=
  .and (frame t a) (.and (link t b) (.and (cells t a b x)
    (.and (cells t a one u) (cells t b one v))))

theorem shiftInputs (h : Proof Γ (inputs t a b x u v)) :
    Proof (raiseCtx Γ) (inputs t.lift a.lift b.lift x.lift u.lift v.lift) :=
  .pair (shiftFrame h.fst) (.pair (shiftLink h.snd.fst)
    (.pair (shiftCells h.snd.snd.fst)
      (.pair (shiftCells h.snd.snd.snd.fst) (shiftCells h.snd.snd.snd.snd))))

theorem matched (h : Proof Γ (inputs t a b x u v)) (k : Proof Γ (cells t x u w)) :
    Proof Γ (product t a v) := by
  have g := h.fst.fst
  have ra := h.fst.snd.fst
  have rb := h.snd.fst
  have cx := h.snd.snd.fst
  have cu := h.snd.snd.snd.fst
  have cv := h.snd.snd.snd.snd
  have l := rightIdentifies g.fst g.snd.snd.fst ra.fst rb.fst cx.snd.fst cu.snd.fst
    cv.snd.fst k.snd.fst
  have r := rightIdentifies g.snd.fst g.snd.snd.snd.fst ra.snd.fst rb.snd.fst cx.snd.snd
    cu.snd.snd cv.snd.snd k.snd.snd
  exact giveProduct (x := w) (.pair k.fst (.pair l r))

theorem fromUpper {y : Term n} (h : Proof Γ (inputs t a b x u v))
    (k : Proof Γ (upper t x u y)) : Proof Γ (product t a v) := by
  let p := cells t.lift x.lift u.lift ⟨y.lift,var 0⟩
  apply Proof.exE (p := p) k
  rw [productLift]
  exact matched (w := ⟨y.lift,var 0⟩) ((shiftInputs h).more p) (.here p _)

theorem simultaneous (h : Proof Γ (inputs t a b x u v)) : Proof Γ (product t a v) := by
  have k := nextProduct h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd.fst.fst
  let p := upper t.lift x.lift u.lift (var 0)
  apply Proof.exE (p := p) k
  rw [productLift]
  exact fromUpper (y := var 0) ((shiftInputs h).more p) (.here p _)

end LTF.D.Internal.Projection
