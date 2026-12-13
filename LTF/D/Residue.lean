import LTF.D.ZeroColumn
import LTF.D.Stability

/-! The arithmetic relation between a table argument and its projection. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add mul)

variable {n m : Nat} {Γ : Context n} {d A a b B : Term n}

def residue (d A a : Term n) : Form n :=
  .ex (.eq A.lift (add a.lift (mul d.lift (var 0))))

theorem residueSub (d A a : Term n) (σ : Laver.Arith.Sub n m) :
    (residue d A a).sub σ = residue (d.sub σ) (A.sub σ) (a.sub σ) := by
  simp only [residue, Form.ex, Form.sub, Term.sub, upTerm] <;> rfl

theorem residueLift (d A a : Term n) :
    (residue d A a).lift = residue d.lift A.lift a.lift := by
  simp only [Form.lift, residueSub, shiftEq]

theorem raiseResidue (h : Proof Γ (residue d A a)) :
    Proof (raiseCtx Γ) (residue d.lift A.lift a.lift) := by
  rw [← residueLift]
  exact shiftProof h

theorem putResidue (q : Term n) (e : Proof Γ (.eq A (add a (mul d q)))) :
    Proof Γ (residue d A a) := by
  apply Proof.exI q
  simp only [Form.inst, Form.sub, Term.sub, unplug]
  exact e

theorem sameResidue (d a : Term n) : Proof Γ (residue d a a) :=
  putResidue (num 0) (sym (tr (addL a (.base (.mul0 d))) (.base (.add0 a))))

theorem largeCongr (h : Proof Γ (residue d A a)) (e : Proof Γ (.eq A B)) :
    Proof Γ (residue d B a) := by
  have k := Proof.replace (residue d.lift (var 0) a.lift) e
  simp only [Form.inst, residueSub, Term.sub, unplug] at k
  exact k h

theorem smallCongr (h : Proof Γ (residue d A a)) (e : Proof Γ (.eq a b)) :
    Proof Γ (residue d A b) := by
  have k := Proof.replace (residue d.lift A.lift (var 0)) e
  simp only [Form.inst, residueSub, Term.sub, unplug] at k
  exact k h

theorem residueUnique (ha : Proof Γ (.lt a d)) (hb : Proof Γ (.lt b d))
    (h : Proof Γ (residue d A a)) (k : Proof Γ (residue d A b)) :
    Proof Γ (.eq a b) := by
  let p := Form.eq A.lift (add a.lift (mul d.lift (var 0)))
  let q := Form.eq A.lift.lift (add b.lift.lift (mul d.lift.lift (var 0)))
  apply Proof.exE h
  have u := Proof.here p (raiseCtx Γ)
  apply Proof.exE ((raiseResidue k).more p)
  have v := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  simp only [Form.lift, Form.sub, shiftEq]
  exact (divisionUnique d.lift.lift a.lift.lift b.lift.lift (var 1) (var 0)
    ((shiftLess ((shiftLess ha).more p)).more q) ((shiftLess ((shiftLess hb).more p)).more q)
    (tr (sym ((shiftEqual u).more q)) v)).snd

theorem residueOfDvd (h : Proof Γ (dividesF d A)) : Proof Γ (residue d A (num 0)) := by
  apply Proof.exE h
  rw [residueLift]
  exact putResidue (var 0) (tr (.here _ _) (sym (zeroPlus (mul d.lift (var 0)))))

theorem successorResidue (h : Proof Γ (residue d A a)) :
    Proof Γ (residue d (Laver.Arith.next A) (Laver.Arith.next a)) := by
  apply Proof.exE h
  rw [residueLift]
  exact putResidue (var 0) (tr (addR (num 1) (.here _ _))
    (sym (succAdd a.lift (mul d.lift (var 0)))))

theorem wrappedResidue (h : Proof Γ (residue d A d)) :
    Proof Γ (residue d A (num 0)) := by
  apply residueOfDvd
  apply Proof.exE h
  rw [divLift]
  exact divIntro (Laver.Arith.next (var 0)) (tr (.here _ _)
    (tr (addSwap d.lift (mul d.lift (var 0))) (sym (.base (.mulS d.lift (var 0))))))

end LTF.D.Internal.Step
