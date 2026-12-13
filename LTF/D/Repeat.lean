import LTF.D.PairStep

/-! Equal entries in a row have equal successors, with either or
both successor columns allowed to wrap. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add)
variable {n m : Nat} {Γ : Context n} {d M a b c x u v w : Term n}

def repeatAt (d M a b c : Term n) : Form n :=
  .ex (.and (C d.lift M.lift a.lift b.lift (var 0))
    (C d.lift M.lift a.lift c.lift (var 0)))

theorem repeatSub (d M a b c : Term n) (σ : Laver.Arith.Sub n m) :
    (repeatAt d M a b c).sub σ =
      repeatAt (d.sub σ) (M.sub σ) (a.sub σ) (b.sub σ) (c.sub σ) := by
  simp only [repeatAt, Form.ex, Form.and, Form.sub, entrySub, upTerm, Term.sub] <;> rfl

theorem repeatLift (d M a b c : Term n) :
    (repeatAt d M a b c).lift = repeatAt d.lift M.lift a.lift b.lift c.lift := by
  simp only [Form.lift, repeatSub, shiftEq]

theorem repeatIntro (h : Proof Γ (C d M a b x)) (k : Proof Γ (C d M a c x)) :
    Proof Γ (repeatAt d M a b c) := by
  apply Proof.exI x
  simp only [Form.inst, Form.and, Form.sub, entrySub, Term.sub, unplug]
  exact .pair h k

theorem repeatRead (h : Proof Γ (repeatAt d M a b c)) (r : Proof Γ (C d M a b x)) :
    Proof Γ (C d M a c x) := by
  let p := Form.and (C d.lift M.lift a.lift b.lift (var 0))
    (C d.lift M.lift a.lift c.lift (var 0))
  apply Proof.exE (p := p) h
  rw [entryLift]
  have k := Proof.here p (raiseCtx Γ)
  have e := ((entryProof d.lift M.lift a.lift b.lift (var 0) x.lift).closed.mp
    k.fst).mp ((raiseEntry r).more p)
  exact moveEntry k.snd e

def active (d M a : Term n) :=
  Form.and (valid d M) (.and (.lt (num 1) d) (.lt a d))

theorem shiftActive (f : Proof Γ (active d M a)) :
    Proof (raiseCtx Γ) (active d.lift M.lift a.lift) :=
  .pair (validLift f.fst) (.pair (shiftLess f.snd.fst) (shiftLess f.snd.snd))

theorem successorPair (f : Proof Γ (active d M a))
    (hb : Proof Γ (.lt b d)) (hc : Proof Γ (.lt c d))
    (rb : Proof Γ (C d M a b x)) (rc : Proof Γ (C d M a c x))
    (k : Proof Γ (C d M a (num 1) u))
    (vb : Proof Γ (C d M b (num 1) v)) (wc : Proof Γ (C d M c (num 1) w)) :
    Proof Γ (repeatAt d M a v w) := by
  have r := (dynamicStep d M a b x u v).closed.mp f.fst
  have z := (r.mp (.pair f.snd.snd (.pair hb f.snd.fst))).mp (.pair vb (.pair rb k))
  let p := Form.and (.lt (var 0) d.lift)
    (.and (C d.lift M.lift a.lift v.lift (var 0)) (C d.lift M.lift x.lift u.lift (var 0)))
  apply Proof.exE (p := p) z
  have y := Proof.here p (raiseCtx Γ)
  have F := (shiftActive f).more p
  have right := Projection.rightIdentifies F.fst F.snd.fst F.snd.snd
    ((shiftLess hc).more p) ((raiseEntry rc).more p) ((raiseEntry k).more p)
    ((raiseEntry wc).more p) y.snd.snd
  rw [repeatLift]
  exact repeatIntro y.snd.fst right

theorem successorOfReadings (f : Proof Γ (active d M a))
    (hb : Proof Γ (.lt b d)) (hc : Proof Γ (.lt c d))
    (rb : Proof Γ (C d M a b x)) (rc : Proof Γ (C d M a c x))
    (vb : Proof Γ (C d M b (num 1) v)) (wc : Proof Γ (C d M c (num 1) w)) :
    Proof Γ (repeatAt d M a v w) := by
  let p := datum d.lift M.lift a.lift (num 1) (var 0)
  apply Proof.exE (p := p) (firstGrowth f.fst f.snd.fst f.snd.snd)
  rw [repeatLift]
  exact successorPair ((shiftActive f).more p) ((shiftLess hb).more p) ((shiftLess hc).more p)
    ((raiseEntry rb).more p) ((raiseEntry rc).more p) (Proof.here p _).snd.fst
    ((raiseEntry vb).more p) ((raiseEntry wc).more p)

theorem successorOfRepeat (f : Proof Γ (active d M a))
    (hb : Proof Γ (.lt b d)) (hc : Proof Γ (.lt c d))
    (h : Proof Γ (repeatAt d M a b c))
    (vb : Proof Γ (C d M b (num 1) v)) (wc : Proof Γ (C d M c (num 1) w)) :
    Proof Γ (repeatAt d M a v w) := by
  let p := Form.and (C d.lift M.lift a.lift b.lift (var 0))
    (C d.lift M.lift a.lift c.lift (var 0))
  apply Proof.exE (p := p) h
  rw [repeatLift]
  have y := Proof.here p (raiseCtx Γ)
  exact successorOfReadings ((shiftActive f).more p)
    ((shiftLess hb).more p) ((shiftLess hc).more p) y.fst y.snd
    ((raiseEntry vb).more p) ((raiseEntry wc).more p)

end LTF.D.Internal.Step
