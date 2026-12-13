import LTF.D.Cycle

/-! Descending induction over a bounded interval of PA. The transition
from a failing upper interval to a valid one locates the offending row. -/
namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (var num)

variable {n : Nat} {Γ : Context n} {a b : Term n}

theorem irreflexive (x : Term n) : Proof Γ (.neg (.lt x x)) :=
  .negI (leftLt (zeroPlus x) (.here _ _)) (addNotLt _ _)

theorem noReverse (h : Proof Γ (.lt a b)) : Proof Γ (.neg (.lt b a)) :=
  .negI (ltTrans (h.more _) (.here _ _)) (irreflexive a)

theorem noReverseSucc (h : Proof Γ (.lt a b)) :
    Proof Γ (.neg (.lt b (Laver.Arith.next a))) :=
  .negI (.mp (.mp (ltLast b a b).closed (.here _ _)) (h.more _)) (irreflexive b)

theorem doubleNeg {p : Form n} (h : Proof Γ (.neg (.neg p))) : Proof Γ p :=
  .reductio (.here _ _) (h.more _)

def fromIndex (d a : Term n) (p : Form (n+1)) :=
  below d (.imp (.neg (.lt (var 0) a.lift)) p)

def above (d a : Term n) (p : Form (n+1)) :=
  below d (.imp (.lt a.lift (var 0)) p)

theorem aboveFromNext (d a : Term n) (p : Form (n+1))
    (h : Proof Γ (fromIndex d (Laver.Arith.next a) p)) : Proof Γ (above d a p) := by
  let b := Form.lt (var 0) d.lift
  have k := (h.fresh.more b).mp (.here _ _)
  exact .gen (.intro (.intro ((k.more _).mp (noReverseSucc (.here _ _)))))

theorem fillIndex (d a : Term n) (p : Form (n+1))
    (h : Proof Γ (above d a p)) (ha : Proof Γ (p.inst a)) :
    Proof Γ (fromIndex d a p) := by
  let b := Form.lt (var 0) d.lift
  let u := Form.neg (.lt (var 0) a.lift)
  let Δ := Form.neg p :: u :: b :: raiseCtx Γ
  have k := (h.fresh.more b).mp (.here _ _)
  have bad : Proof Δ (.neg (.lt a.lift (var 0))) :=
    .negI ((((k.more u).more (.neg p)).more _).mp (.here _ _))
      ((Proof.here (.neg p) (u :: b :: raiseCtx Γ)).more _)
  have he := antisymmGap a.lift (var 0) bad ((Proof.here u _).more _)
  have hp : Proof Δ p := by
    rw [← currentInst p]
    apply Proof.replace (p.sub (Sub.shift n).up) he
    rw [liftInst]
    exact (((shiftProof ha).more b).more u).more _
  exact .gen (.intro (.intro (.reductio hp (.here _ _))))

def insertAfter (p : Form (n+1)) : Form (n+2) := p.sub (Sub.shift n).up

def failsAt (d : Term n) (p : Form (n+1)) : Form (n+1) :=
  .neg (fromIndex d.lift (var 0) (insertAfter p))

theorem failsInst (d : Term n) (p : Form (n+1)) (u : Term n) :
    (failsAt d p).inst u = .neg (fromIndex d u p) := by
  simp only [failsAt, fromIndex, below, Form.inst, Form.sub, Term.sub, upTerm,
    unplug, insertAfter, restoreBody] <;> rfl

theorem afterSuc (p : Form (n+1)) :
    (insertAfter p).sub (succSub n).up = insertAfter p := by
  unfold insertAfter
  rw [Supply.composed, Supply.composedUp]
  have e : (fun i => (Sub.shift n i).sub (succSub n)) = Sub.shift n := by
    funext i
    simp [Sub.shift, Term.sub, succSub]
  rw [e]

theorem failsSuc (d : Term n) (p : Form (n+1)) :
    (failsAt d p).sub (succSub n) =
      .neg (fromIndex d.lift (Laver.Arith.next (var 0)) (insertAfter p)) := by
  simp only [failsAt, fromIndex, below, Form.sub, Term.sub, upTerm, skeep, afterSuc] <;> rfl

def descentStep (d : Term n) (p : Form (n+1)) : Form (n+1) :=
  .imp (.lt (var 0) d.lift) (.imp (above d.lift (var 0) (insertAfter p)) p)

theorem excludeChange (d : Term n) (p : Form (n+1))
    (h : Proof (raiseCtx Γ) (descentStep d p)) :
    Proof Γ (.all (.neg (changeAt d (failsAt d p)))) := by
  let r := changeAt d (failsAt d p)
  have k := Proof.here r (raiseCtx Γ)
  have t : Proof (r :: raiseCtx Γ) (.neg ((failsAt d p).sub (succSub n))) := k.snd.snd
  rw [failsSuc] at t
  have ok := doubleNeg t
  have u := aboveFromNext d.lift (var 0) (insertAfter p) ok
  have v := ((h.more r).mp k.fst).mp u
  have w := fillIndex d.lift (var 0) (insertAfter p) u (by
    unfold insertAfter
    rw [currentInst]
    exact v)
  exact .gen (.negI w k.snd.fst)

theorem downward (d : Term n) (p : Form (n+1))
    (h : Proof (raiseCtx Γ) (descentStep d p)) : Proof Γ (below d p) := by
  let r := failsAt d p
  let b := Form.neg (below d p)
  have start : Proof (b :: Γ) (r.inst (num 0)) := by
    unfold r
    rw [failsInst]
    let z := fromIndex d (num 0) p
    have k := (Proof.here z (b :: Γ)).fresh
    have v : Proof (z :: b :: Γ) (below d p) :=
      .gen (.intro (((k.more _).mp (.here _ _)).mp (notLtZero _)))
    exact .negI v ((Proof.here b Γ).more _)
  have stop : Proof Γ (.neg (r.inst d)) := by
    unfold r
    rw [failsInst]
    have last : Proof Γ (fromIndex d d p) := by
      let a := Form.lt (var 0) d.lift
      apply Proof.gen
      apply Proof.intro
      apply Proof.intro
      exact .reductio (((Proof.here a (raiseCtx Γ)).more (.neg a)).more _) ((Proof.here _ _).more _)
    exact .negI (last.more _) (.here _ _)
  exact .reductio ((excludeChange d p h).more b)
    (((boundary d r).closed.mp start).mp (stop.more b))

end LTF.D.Internal
