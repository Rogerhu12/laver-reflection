import LTF.D.Transfer
import LTF.D.BlockOrder
import LTF.D.Shift

/-! Arithmetic for the internal midpoint argument. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add mul)
open LTF.D.Internal.Block (ltAddR)
variable {n : Nat} {Γ : Context n} {d p q h t : Term n}

theorem cancelLtLeft (a : Term n) (r : Proof Γ (.lt (add a p) (add a q))) :
    Proof Γ (.lt p q) := by
  let e := Form.eq (add a.lift q.lift)
    (add (add a.lift p.lift) (Laver.Arith.next (var 0)))
  apply Proof.exE (p := e) ((Proof.base (.ldef (add a p) (add a q))).fst.mp r)
  have k := tr (Proof.here e (raiseCtx Γ)) (assoc _ _ _)
  let u := add p.lift (Laver.Arith.next (var 0))
  have f := tr (addSwap q.lift a.lift) (tr k (addSwap a.lift u))
  simp only [Form.lift, Form.sub, shiftEq]
  apply Proof.mp (Proof.snd (Proof.base (.ldef p.lift q.lift)))
  apply Proof.exI (var 0)
  simp only [Form.inst, Form.sub, Term.sub, unplug]
  exact (cancelSum q.lift u a.lift).mp f

theorem otherHalf (dd : Proof Γ (.eq (add h h) d))
    (big : Proof Γ (.lt h p)) (e : Proof Γ (.eq (add p q) d)) :
    Proof Γ (.lt q h) :=
  cancelLtLeft h (rightLt (ltAddR q big) (tr e (sym dd)))

theorem splitDivisor (e : Proof Γ (.eq (add p q) d)) (v : Proof Γ (dividesF t p))
    (w : Proof Γ (dividesF t d)) : Proof Γ (dividesF t q) := by
  let b := Form.eq p.lift (mul t.lift (var 0))
  apply Proof.exE (p := b) v
  rw [divLift]
  have wd := shiftProof w
  rw [divLift] at wd
  have eq := tr (sym ((shiftEqual e).more b))
    (tr (addSwap p.lift q.lift) (addL q.lift (Proof.here b _)))
  exact (pullMultiple t.lift q.lift (var 0)).closed.mp (divCongr eq (wd.more b))

theorem positiveSucc (p : Term n) : Proof Γ (.lt (num 0) (Laver.Arith.next p)) :=
  ltOfNotGt (selfNext _) (.negI ((cancelSuccLt _ _).closed.mp (.here _ _)) (notLtZero _))

theorem positiveNe (r : Proof Γ (.lt (num 0) p)) : Proof Γ (.neg (.eq p (num 0))) :=
  .negI (rightLt (r.more _) (.here _ _)) (noSelf (num 0))

theorem twicePow (x : Term n) :
    Proof Γ (.eq (add (two x) (two x)) (two (Laver.Arith.next x))) :=
  sym (tr (.base (.powS (num 2) x)) (twice _))

end LTF.D.Internal.Step
