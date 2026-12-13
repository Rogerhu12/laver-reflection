import LTF.D.Power
import LTF.D.Emit

/-! Internal order lemmas used to put the selected power inside the table. -/
namespace LTF.D.Internal

open LTF.D.Internal.Supply (composed)

set_option maxHeartbeats 1000000

open Laver.Arith
open Laver.Arith.Term (var num add)
variable {n : Nat} {Γ : Context n} {a b c : Term n}

theorem leftLt (h : Proof Γ (.eq a b)) (k : Proof Γ (.lt b c)) : Proof Γ (.lt a c) := by
  have u := Proof.replace (.lt (var 0) c.lift) (sym h)
  simp only [Form.inst, Form.sub, Term.sub, unplug] at u
  exact u k

theorem succAdd (x y : Term n) :
    Proof Γ (.eq (add (Laver.Arith.next x) y) (Laver.Arith.next (add x y))) := by
  let p : Form (n+1) := .eq (add (Laver.Arith.next x.lift) (var 0))
    (Laver.Arith.next (add x.lift (var 0)))
  have h : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, Term.sub, Laver.Arith.next, unplug]
      exact tr (.base (.add0 (Laver.Arith.next x))) (sym (addR (num 1) (.base (.add0 x))))
    · have ih := Proof.here p []
      simp only [p, Form.sub, Term.sub, Laver.Arith.next, skeep]
      exact tr (.base (.addS (Laver.Arith.next x.lift) (var 0)))
        (tr (addR (num 1) ih) (sym (addR (num 1) (.base (.addS x.lift (var 0))))))
  have k := h.spec y
  simp only [p, Form.inst, Form.sub, Term.sub, Laver.Arith.next, unplug] at k
  exact k.closed

def gapF (x y : Term n) : Form n := .ex (.eq y.lift (add x.lift (var 0)))

theorem giveGap {x y : Term n} (u : Term n) (h : Proof Γ (.eq y (add x u))) :
    Proof Γ (gapF x y) := by
  apply Proof.exI u
  simp only [Form.inst, Form.sub, Term.sub, unplug]
  exact h

theorem gapStep (x y : Term n) : Proof [] (.imp (gapF x y)
    (.imp (.neg (.lt y (Laver.Arith.next x))) (gapF (Laver.Arith.next x) y))) := by
  let A := Form.neg (.lt y (Laver.Arith.next x))
  let B := gapF (Laver.Arith.next x) y
  let p : Form (n+1) := .imp (.eq y.lift (add x.lift (var 0))) (Form.imp A B).lift
  have k : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · change Proof [] (.imp (.eq (y.lift.sub (Sub.plug (num 0)))
        (add (x.lift.sub (Sub.plug (num 0))) (num 0))) ((Form.imp A B).lift.inst (num 0)))
      rw [unplug, unplug, restore]
      have e := Proof.here (.eq y (add x (num 0))) []
      have lt := leftLt (tr e (.base (.add0 x))) (selfNext x)
      exact .intro (.intro (.reductio ((lt.more A).more (.neg B)) ((Proof.here A _).more _)))
    · have r : B.lift = gapF (Laver.Arith.next x.lift) y.lift := by
        simp only [B, gapF, Form.lift, Form.ex, Form.sub, Term.sub, upTerm, shiftEq] <;> rfl
      have keep : ((Form.imp A B).lift).sub (succSub n) = (Form.imp A B).lift := by
        unfold Form.lift
        rw [composed]
        have e : (fun i => (Sub.shift n i).sub (succSub n)) = Sub.shift n := by
          funext i
          simp [Sub.shift, Term.sub, succSub]
        rw [e]
      change Proof [p] (.imp (.eq (y.lift.sub (succSub n))
        (add (x.lift.sub (succSub n)) (Laver.Arith.next (var 0))))
          (((Form.imp A B).lift).sub (succSub n)))
      rw [skeep, skeep, keep]
      change Proof [p] (.imp (.eq y.lift (add x.lift (Laver.Arith.next (var 0))))
        (.imp A.lift B.lift))
      rw [r]
      have e := Proof.here (.eq y.lift (add x.lift (Laver.Arith.next (var 0)))) [p]
      exact .intro (.intro ((giveGap (var 0) (tr e (tr (.base (.addS x.lift (var 0)))
        (sym (succAdd x.lift (var 0)))))).more _))
  exact .intro (.exE (p := .eq y.lift (add x.lift (var 0))) (.here _ _)
    (k.fresh.closed.mp (.here _ _)))

theorem gapOfNot (x y : Term n) : Proof [] (.imp (.neg (.lt y x)) (gapF x y)) := by
  let p : Form (n+1) := .imp (.neg (.lt y.lift (var 0))) (gapF (var 0) y.lift)
  have h : Proof [] (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, gapF, Form.ex, Term.sub, upTerm, unplug]
      exact .intro (giveGap y (sym (zeroPlus y)))
    · have k := Proof.here p []
      have t : Proof [.neg (.lt y.lift (Laver.Arith.next (var 0))),p]
          (.neg (.lt y.lift (var 0))) := by
        apply Proof.negI (q := .lt y.lift (Laver.Arith.next (var 0)))
        · exact ltTrans (b := var 0) (.here _ _) (selfNext _)
        · exact (Proof.here _ _).more _
      have step := gapStep (var 0) y.lift
      simp only [p, Form.sub, gapF, Form.ex, Term.sub, upTerm, skeep]
      exact .intro (.mp (.mp step.closed ((k.more _).mp t)) (.here _ _))
  have k := h.spec x
  simp only [p, Form.inst, Form.sub, gapF, Form.ex, Term.sub, upTerm, unplug] at k
  exact k

theorem gapLeft (x y z : Term n) :
    Proof [] (.imp (gapF x y) (.imp (.lt y z) (.lt x z))) := by
  apply Proof.intro
  apply Proof.intro
  have h := (Proof.here (gapF x y) []).more (.lt y z)
  refine Proof.exE h ?_
  have k : Proof (raiseCtx [.lt y z,gapF x y]) (.lt y.lift z.lift) := by
    have d : Proof (raiseCtx [.lt y z,gapF x y]) (Form.lt y z).lift := .here _ _
    simpa only [Form.lift, Form.sub, shiftEq] using d
  refine Proof.exE (Proof.mp (Proof.fst (Proof.base (.ldef y.lift z.lift))) (k.more _)) ?_
  simp only [raiseCtx, List.map, Form.lift, Form.sub, shiftEq]
  exact closeGap x.lift.lift y.lift.lift z.lift.lift (var 1) (var 0)
    (.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (.here _ _)

theorem ltOfNotGt (h : Proof Γ (.lt a b)) (k : Proof Γ (.neg (.lt c b))) :
    Proof Γ (.lt a c) := by
  apply Proof.reductio (q := .lt c b)
  · have u := (gapOfNot c a).closed (Γ := .neg (.lt a c) :: Γ)
    exact .mp (.mp (gapLeft c a b).closed (u.mp (.here _ _))) (h.more _)
  · exact k.more _

end LTF.D.Internal
