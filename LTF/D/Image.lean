import LTF.D.Upper

/-! An entry of the induced operation on the upper representatives. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (var num add)
variable {n m : Nat} {Γ : Context n} {h M a b x A B X : Term n}

def image (h M a b x : Term n) : Form n :=
  .all (.imp (upper h.lift a.lift (var 0))
    (.all (.imp (upper h.lift.lift b.lift.lift (var 0))
      (.all (.imp (upper h.lift.lift.lift x.lift.lift.lift (var 0))
        (C (add h.lift.lift.lift h.lift.lift.lift) M.lift.lift.lift (var 2) (var 1) (var 0)))))))

theorem imageSub (h M a b x : Term n) (σ : Laver.Arith.Sub n m) :
    (image h M a b x).sub σ = image (h.sub σ) (M.sub σ) (a.sub σ) (b.sub σ) (x.sub σ) := by
  simp only [image, Form.sub, upperSub, entrySub, Term.sub, upTerm] <;> rfl

theorem imageLift (h M a b x : Term n) :
    (image h M a b x).lift = image h.lift M.lift a.lift b.lift x.lift := by
  simp only [Form.lift, imageSub, shiftEq]

theorem raiseImage (c : Proof Γ (image h M a b x)) :
    Proof (raiseCtx Γ) (image h.lift M.lift a.lift b.lift x.lift) := by
  rw [← imageLift]
  exact shiftProof c

theorem imageIntro (l : Proof Γ (upper h a A)) (r : Proof Γ (upper h b B))
    (z : Proof Γ (upper h x X)) (c : Proof Γ (C (add h h) M A B X)) :
    Proof Γ (image h M a b x) := by
  let p := upper h.lift a.lift (var 0)
  let q := upper h.lift.lift b.lift.lift (var 0)
  let t := upper h.lift.lift.lift x.lift.lift.lift (var 0)
  have i := upperSingle ((raiseUpper l).more p) (Proof.here p _)
  have j := upperSingle ((raiseUpper ((raiseUpper r).more p)).more q) (Proof.here q _)
  have k := upperSingle ((raiseUpper ((raiseUpper ((raiseUpper z).more p)).more q)).more t)
    (Proof.here t _)
  have u := moveRow ((raiseEntry c).more p) i
  have v := moveColumn ((raiseEntry u).more q) j
  exact .gen (.intro (.gen (.intro (.gen (.intro (moveEntry ((raiseEntry v).more t) k))))))

theorem imageRead (c : Proof Γ (image h M a b x)) (l : Proof Γ (upper h a A))
    (r : Proof Γ (upper h b B)) (z : Proof Γ (upper h x X)) :
    Proof Γ (C (add h h) M A B X) := by
  have i := c.spec A
  simp only [Form.inst, Form.sub, upperSub, entrySub, Term.sub, upTerm, unplug] at i
  have j := (i.mp l).spec B
  simp only [Form.inst, Form.sub, upperSub, entrySub, Term.sub, upTerm, unplug] at j
  have k := (j.mp r).spec X
  simp only [Form.inst, Form.sub, upperSub, entrySub, Term.sub, unplug] at k
  have w := k.mp z
  change Proof Γ (C (add h h) M ((A.lift.lift.sub (Sub.plug B).up).sub (Sub.plug X))
    (B.lift.sub (Sub.plug X)) X) at w
  simp only [upTerm, unplug] at w
  exact w

end LTF.D.Internal.Step
