import LTF.D.Image

/-! The upper representatives form a closed subalgebra. A nonzero
product in a positive row is above that row, and the identity row
returns the chosen representative of the column. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (var num add)
variable {n m : Nat} {Γ : Context n} {h M a b x A B X : Term n}

theorem largeHalf (hh : Proof Γ (.lt (num 1) h)) : Proof Γ (.lt (num 1) (add h h)) :=
  ltTrans hh (Block.afterAdd h (zeroInside hh))

theorem upperProduct (f : Proof Γ (valid (add h h) M)) (hh : Proof Γ (.lt (num 1) h))
    (l : Proof Γ (upper h a A)) (r : Proof Γ (upper h b B))
    (v : Proof Γ (datum (add h h) M A B X)) :
    Proof Γ (.ex (upper h.lift (var 0) X.lift)) := by
  apply upperCases a
  · let p := Form.lt (num 0) a
    have high := rightLt (Block.afterAdd h (Proof.here p Γ))
      (sym ((l.snd.snd.snd.more p).mp (.here _ _)))
    apply upperCases X
    · let q := Form.lt (num 0) X
      have e := ((v.snd.snd.more p).more q).mp (positiveNe (Proof.here q _))
      exact upperBack ((v.fst.more p).more q) (ltTrans (high.more q) e)
    · exact upperPreimage (upperChange (upperZero ((hh.more p).more _)) (sym (.here _ _)))
  · let p := Form.eq a (num 0)
    have z := (l.snd.snd.fst.more p).mp (.here _ _)
    have e := identityEntry f (largeHalf hh) r.snd.fst
    have k := ((entryProof (add h h) M (num 0) B B X).closed.mp (e.more p)).mp
      (moveRow (v.snd.fst.more p) z)
    exact upperPreimage (upperChange (r.more p) k)

def output (h M a b : Term n) : Form n :=
  .ex (.and (.lt (var 0) h.lift) (image h.lift M.lift a.lift b.lift (var 0)))

theorem outputSub (h M a b : Term n) (σ : Laver.Arith.Sub n m) :
    (output h M a b).sub σ = output (h.sub σ) (M.sub σ) (a.sub σ) (b.sub σ) := by
  simp only [output, Form.ex, Form.and, Form.sub, imageSub, Term.sub, upTerm] <;> rfl

theorem outputLift (h M a b : Term n) :
    (output h M a b).lift = output h.lift M.lift a.lift b.lift := by
  simp only [Form.lift, outputSub, shiftEq]

theorem outputIntro (z : Proof Γ (.lt x h)) (k : Proof Γ (image h M a b x)) :
    Proof Γ (output h M a b) := by
  apply Proof.exI x
  simp only [Form.inst, Form.and, Form.sub, imageSub, Term.sub, unplug]
  exact .pair z k

theorem outputFromCell (f : Proof Γ (valid (add h h) M)) (hh : Proof Γ (.lt (num 1) h))
    (l : Proof Γ (upper h a A)) (r : Proof Γ (upper h b B))
    (v : Proof Γ (datum (add h h) M A B X)) : Proof Γ (output h M a b) := by
  let p := upper h.lift (var 0) X.lift
  apply Proof.exE (p := p) (upperProduct f hh l r v)
  rw [outputLift]
  have z := Proof.here p (raiseCtx Γ)
  exact outputIntro (x := var 0) z.fst (imageIntro ((raiseUpper l).more p)
    ((raiseUpper r).more p) z ((raiseEntry v.snd.fst).more p))

theorem outputFromUpper (f : Proof Γ (valid (add h h) M)) (hh : Proof Γ (.lt (num 1) h))
    (l : Proof Γ (upper h a A)) (r : Proof Γ (upper h b B)) :
    Proof Γ (output h M a b) := by
  let p := datum (add h.lift h.lift) M.lift A.lift B.lift (var 0)
  apply Proof.exE (p := p) (findEntry f (largeHalf hh) l.snd.fst r.snd.fst)
  rw [outputLift]
  exact outputFromCell ((validLift f).more p) ((shiftLess hh).more p)
    ((raiseUpper l).more p) ((raiseUpper r).more p) (Proof.here p _)

theorem imageTotal (f : Proof Γ (valid (add h h) M)) (hh : Proof Γ (.lt (num 1) h))
    (ha : Proof Γ (.lt a h)) (hb : Proof Γ (.lt b h)) : Proof Γ (output h M a b) := by
  let p := upper h.lift a.lift (var 0)
  let q := upper h.lift.lift b.lift.lift (var 0)
  apply Proof.exE (p := p) (upperTotal hh ha)
  rw [outputLift]
  apply Proof.exE (p := q) ((upperTotal (shiftLess hh) (shiftLess hb)).more p)
  rw [outputLift]
  exact outputFromUpper ((validLift ((validLift f).more p)).more q)
    ((shiftLess ((shiftLess hh).more p)).more q)
    ((raiseUpper (Proof.here p _)).more q) (Proof.here q _)

end LTF.D.Internal.Step
