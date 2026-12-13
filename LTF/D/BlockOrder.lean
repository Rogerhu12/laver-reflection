import LTF.D.Descent

/-! Arithmetic for appending an entry to a fixed-base column. -/
namespace LTF.D.Internal.Block

open Laver.Arith
open Laver.Arith.Term (num var add mul pow)
variable {n : Nat} {Γ : Context n} {a b c d : Term n}

theorem ltAddL (x : Term n) (h : Proof Γ (.lt a b)) :
    Proof Γ (.lt (add x a) (add x b)) := by
  apply Proof.exE (Proof.mp (Proof.fst (Proof.base (.ldef a b))) h)
  simp only [Form.lift, Form.sub, shiftEq, Term.lift]
  apply Proof.mp (Proof.snd (Proof.base (.ldef (add x.lift a.lift) (add x.lift b.lift))))
  apply Proof.exI (var 0)
  simp only [Form.inst, Form.sub, Term.sub, unplug]
  exact tr (addL x.lift (.here _ _)) (sym (assoc _ _ _))

theorem ltAddR (x : Term n) (h : Proof Γ (.lt a b)) :
    Proof Γ (.lt (add a x) (add b x)) :=
  rightLt (leftLt (addSwap a x) (ltAddL x h)) (addSwap x b)

theorem afterAdd (x : Term n) (h : Proof Γ (.lt (num 0) b)) :
    Proof Γ (.lt x (add x b)) :=
  leftLt (sym (.base (.add0 x))) (ltAddL x h)

theorem underSum (x : Term n) (h : Proof Γ (.lt a (Laver.Arith.next b))) :
    Proof Γ (.lt a (Laver.Arith.next (add x b))) :=
  ltOfNotGt h (.negI ((cancelSuccLt (add x b) b).closed.mp (.here _ _)) (addNotLt _ _))

theorem leTrans (h : Proof Γ (.lt a (Laver.Arith.next b)))
    (k : Proof Γ (.lt b (Laver.Arith.next c))) : Proof Γ (.lt a (Laver.Arith.next c)) :=
  ((ltLast a b (Laver.Arith.next c)).closed.mp h).mp k

theorem mulBound (hd : Proof Γ (.lt (num 0) d)) (x : Term n) :
    Proof Γ (.lt x (Laver.Arith.next (mul d x))) := by
  let p : Form (n+1) := .lt (var 0) (Laver.Arith.next (mul d.lift (var 0)))
  have k : Proof Γ (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, Term.sub, unplug, Laver.Arith.next]
      exact rightLt (selfNext _) (sym (addR (num 1) (.base (.mul0 d))))
    · let t := mul d.lift (var 0)
      have lt := rightLt (afterAdd t ((shiftLess hd).more p))
        (sym (.base (.mulS d.lift (var 0))))
      have h := ((ltLast (var 0) t (mul d.lift (Laver.Arith.next (var 0)))).closed.mp
        (Proof.here p (raiseCtx Γ))).mp lt
      simp only [p, Form.sub, Term.sub, skeep, Laver.Arith.next]
      exact (bothSucc _ _).closed.mp h
  have r := k.spec x
  simp only [p, Form.inst, Form.sub, Term.sub, unplug, Laver.Arith.next] at r
  exact r

theorem posMul (h : Proof Γ (.lt (num 0) a)) (k : Proof Γ (.lt (num 0) b)) :
    Proof Γ (.lt (num 0) (mul a b)) := by
  have t := mulBound h b
  have h' : Proof Γ (.neg (.lt (mul a b) b)) :=
    .negI (t.more _) (noReverseSucc (.here _ _))
  exact ltOfNotGt k h'

theorem posPow (hd : Proof Γ (.lt (num 0) d)) (i : Term n) :
    Proof Γ (.lt (num 0) (pow d i)) := by
  let p : Form (n+1) := .lt (num 0) (pow d.lift (var 0))
  have h : Proof Γ (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, Term.sub, unplug]
      exact rightLt (selfNext (num 0)) (sym (tr (.base (.pow0 d)) (.base (.numeral 0))))
    · simp only [p, Form.sub, Term.sub, skeep]
      exact rightLt (posMul (Proof.here p (raiseCtx Γ)) ((shiftLess hd).more p))
        (sym (.base (.powS d.lift (var 0))))
  have k := h.spec i
  simp only [p, Form.inst, Form.sub, Term.sub, unplug] at k
  exact k

theorem powCongr (d : Term n) (h : Proof Γ (.eq a b)) :
    Proof Γ (.eq (pow d a) (pow d b)) := by
  have k := Proof.replace (.eq (pow d.lift a.lift) (pow d.lift (var 0))) h
  simp only [Form.inst, Form.sub, Term.sub, unplug] at k
  exact k (.refl _)

theorem powSum (d x y : Term n) :
    Proof Γ (.eq (pow d (add x y)) (mul (pow d x) (pow d y))) := by
  let p : Form (n+1) := .eq (pow d.lift (add x.lift (var 0)))
    (mul (pow d.lift x.lift) (pow d.lift (var 0)))
  have h : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, Term.sub, unplug]
      exact tr (powCongr d (.base (.add0 x)))
        (sym (tr (mulL (pow d x) (.base (.pow0 d))) (mulOneRight _)))
    · have ih := Proof.here p []
      simp only [p, Form.sub, Term.sub, skeep]
      exact tr (powCongr d.lift (.base (.addS x.lift (var 0))))
        (tr (.base (.powS d.lift (add x.lift (var 0))))
          (tr (mulR d.lift ih)
            (tr (mulAssoc (pow d.lift x.lift) (pow d.lift (var 0)) d.lift)
              (sym (mulL (pow d.lift x.lift) (.base (.powS d.lift (var 0))))))))
  have k := h.spec y
  simp only [p, Form.inst, Form.sub, Term.sub, unplug] at k
  exact k.closed

end LTF.D.Internal.Block
