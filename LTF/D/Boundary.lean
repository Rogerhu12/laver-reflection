import LTF.D.Inside

/-! A finite change of truth value located by arithmetic induction.
All indices, including the bound, are object variables. -/
namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (var num add mul)


variable {n : Nat} {Γ : Context n}

theorem cancelSuccLt (x y : Term n) :
    Proof [] (.imp (.lt (Laver.Arith.next x) (Laver.Arith.next y)) (.lt x y)) := by
  apply Proof.intro
  refine Proof.exE (Proof.mp (Proof.fst (Proof.base
    (.ldef (Laver.Arith.next x) (Laver.Arith.next y)))) (.here _ _)) ?_
  simp only [Form.lift, Form.sub, shiftEq]
  apply Proof.mp (Proof.snd (Proof.base (.ldef x.lift y.lift)))
  apply Proof.exI (var 0)
  simp only [Form.inst, Form.sub, Term.sub, unplug]
  apply Proof.mp (Proof.base (.inj y.lift (add x.lift (Laver.Arith.next (var 0)))))
  exact tr (.here _ _) (succAdd x.lift (Laver.Arith.next (var 0)))

def stays (s : Term n) (r : Form (n+1)) : Form n :=
  below s (.imp r (r.sub (succSub n)))

def changeAt (s : Term n) (r : Form (n+1)) : Form (n+1) :=
  .and (.lt (var 0) s.lift) (.and r (.neg (r.sub (succSub n))))

theorem propagate (s : Term n) (r : Form (n+1)) :
    Proof [] (.imp (r.inst (num 0)) (.imp (stays s r) (r.inst s))) := by
  let p := Form.imp (.lt (var 0) (Laver.Arith.next s.lift)) r
  let Δ := [stays s r, r.inst (num 0)]
  have allp : Proof Δ (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · change Proof Δ (.imp _ (r.inst (num 0)))
      exact .intro (((Proof.here (r.inst (num 0)) []).more (stays s r)).more _)
    · let bound := Form.lt (Laver.Arith.next (var 0)) (Laver.Arith.next s.lift)
      have k : Proof (raiseCtx Δ) (.imp (.lt (var 0) s.lift) (.imp r (r.sub (succSub n)))) :=
        (Proof.here (stays s r) [r.inst (num 0)]).fresh
      have lt : Proof (bound :: p :: raiseCtx Δ) (.lt (var 0) s.lift) :=
        (cancelSuccLt (var 0) s.lift).closed.mp (.here _ _)
      have prev := ((Proof.here p (raiseCtx Δ)).more bound).mp (ltTrans lt (selfNext s.lift))
      change Proof (p :: raiseCtx Δ) (.imp (.lt (Laver.Arith.next (var 0))
        (Laver.Arith.next (s.lift.sub (succSub n)))) (r.sub (succSub n)))
      rw [skeep]
      exact .intro (((k.more p).more bound).mp lt |>.mp prev)
  have last := allp.spec s
  change Proof Δ (.imp (.lt s (Laver.Arith.next (s.lift.sub (Sub.plug s)))) (r.inst s)) at last
  rw [unplug] at last
  exact .intro (.intro (last.mp (selfNext s)))

theorem boundary (s : Term n) (r : Form (n+1)) :
    Proof [] (.imp (r.inst (num 0)) (.imp (.neg (r.inst s)) (.ex (changeAt s r)))) := by
  let negEnd := Form.neg (r.inst s)
  let no := Form.all (.neg (changeAt s r))
  let Δ := [no,negEnd,r.inst (num 0)]
  have k := Proof.here no [negEnd,r.inst (num 0)]
  have step : Proof Δ (stays s r) := by
    let lt := Form.lt (var 0) s.lift
    let negNext := Form.neg (r.sub (succSub n))
    apply Proof.gen
    apply Proof.intro
    apply Proof.intro
    apply Proof.reductio (q := changeAt s r)
    · exact .pair (((Proof.here lt (raiseCtx Δ)).more r).more negNext)
        (.pair ((Proof.here r _).more negNext) (.here _ _))
    · exact ((k.fresh.more lt).more r).more negNext
  have start : Proof Δ (r.inst (num 0)) := ((Proof.here _ []).more negEnd).more no
  have last := ((propagate s r).closed.mp start).mp step
  exact .intro (.intro (.negI last ((Proof.here negEnd _).more no)))

def powerDivides (z : Term n) : Form (n+1) := dividesF (two (var 0)) z.lift

theorem powerDivides_inst (z t : Term n) :
    (powerDivides z).inst t = dividesF (two t) z := by
  simp only [powerDivides, dividesF, Form.inst, Form.ex, Form.sub, Term.sub, upTerm, unplug,
    two] <;> rfl

theorem change_value (s z : Term n) :
    changeAt s (powerDivides z) = valueF s.lift (var 0) z.lift := by
  simp only [changeAt, valueF, powerDivides, dividesF, Form.ex, Form.sub, Term.sub, upTerm,
    skeep, two] <;> rfl

theorem valueFromEnds {s z : Term n}
    (lo : Proof Γ (dividesF (two (num 0)) z))
    (hi : Proof Γ (.neg (dividesF (two s) z))) :
    Proof Γ (.ex (valueF s.lift (var 0) z.lift)) := by
  have h := boundary s (powerDivides z)
  rw [powerDivides_inst, powerDivides_inst, change_value] at h
  exact (h.closed.mp lo).mp hi

end LTF.D.Internal
