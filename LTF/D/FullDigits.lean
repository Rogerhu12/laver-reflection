import LTF.D.DigitCollection

/-! PA collection using every digit below a positive radix, including its
largest digit. The relation has its output in slot 0 and its index in slot 1. -/
namespace LTF.D.Internal.Full

open Laver.Arith
open Laver.Arith.Term (var num pow)
open LTF.D.Internal.Block hiding readable digitSpec packedDigits digitSpecSub packedSub
  packedLift putDigits getDigit preserveLower readableInst appendDigit extendSpec
  extendPacked collectDigits

variable {n m : Nat} {Γ : Context n}
variable {s L M i x : Term n} {R : Form (n+2)}

def readable (s M : Term n) (R : Form (n+2)) : Form (n+1) :=
  .ex (.and (.lt (var 0) s.lift.lift) (.and R
    (readF s.lift.lift M.lift.lift (var 1) (var 0))))

def digitSpec (s L M : Term n) (R : Form (n+2)) : Form n :=
  .and (.lt M (pow s L)) (below L (readable s M R))

def packedDigits (s L : Term n) (R : Form (n+2)) : Form n :=
  .ex (digitSpec s.lift L.lift (var 0) (raiseRel R))

theorem digitSpecSub (s L M : Term n) (R : Form (n+2)) (σ : Laver.Arith.Sub n m) :
    (digitSpec s L M R).sub σ =
      digitSpec (s.sub σ) (L.sub σ) (M.sub σ) (R.sub σ.up.up) := by
  simp only [digitSpec, readable, below, Form.and, Form.ex, Form.sub,
    readSub, Term.sub, upTerm] <;> rfl

theorem packedSub (s L : Term n) (R : Form (n+2)) (σ : Laver.Arith.Sub n m) :
    (packedDigits s L R).sub σ = packedDigits (s.sub σ) (L.sub σ) (R.sub σ.up.up) := by
  simp only [packedDigits, Form.ex, Form.sub, digitSpecSub, upTerm, Term.sub, raiseRelSub] <;> rfl

theorem packedLift (s L : Term n) (R : Form (n+2)) :
    (packedDigits s L R).lift = packedDigits s.lift L.lift (raiseRel R) := by
  simp only [Form.lift, packedSub, shiftEq, raiseRel]

theorem putDigits (v : Proof Γ (digitSpec s L M R)) : Proof Γ (packedDigits s L R) := by
  apply Proof.exI M
  simp only [Form.inst, digitSpecSub, Term.sub, unplug, raiseRelPlug]
  exact v

theorem getDigit (v : Proof Γ (digitSpec s L M R)) (lt : Proof Γ (.lt i L)) :
    Proof Γ (.ex (.and (.lt (var 0) s.lift) (.and (indexed R i)
      (readF s.lift M.lift i.lift (var 0))))) := by
  have r := specializeBelow v.snd lt
  simp only [readable, Form.inst, Form.ex, Form.and, Form.sub, readSub, Term.sub,
    upTerm, unplug] at r
  exact r

theorem preserveLower (hs : Proof Γ (.lt (num 0) s))
    (v : Proof Γ (digitSpec s L M R)) (x : Term n) :
    Proof Γ (below L (readable s (Block.append s M L x) R)) := by
  let b := Form.lt (var 0) L.lift
  let p := Form.and (.lt (var 0) s.lift.lift) (.and R
    (readF s.lift.lift M.lift.lift (var 1) (var 0)))
  have k := (v.snd.fresh.more b).mp (Proof.here b _)
  have prev := Proof.here p (raiseCtx (b :: raiseCtx Γ))
  have lt := (shiftLess (Proof.here b (raiseCtx Γ))).more p
  have hs' := (shiftLess ((shiftLess hs).more b)).more p
  have keep := preserveRead hs' prev.snd.snd lt x.lift.lift
  apply Proof.gen
  apply Proof.intro
  apply Proof.exE (p := p) k
  exact repack (.pair prev.fst (.pair prev.snd.fst keep))

theorem readableInst (s M i : Term n) (R : Form (n+2)) :
    (readable s M R).inst i = .ex (.and (.lt (var 0) s.lift) (.and (indexed R i)
      (readF s.lift M.lift i.lift (var 0)))) := by
  simp only [readable, indexed, Form.inst, Form.ex, Form.and, Form.sub, readSub,
    upTerm, Term.sub, unplug] <;> rfl

theorem appendDigit (hs : Proof Γ (.lt (num 0) s))
    (v : Proof Γ (digitSpec s L M R)) (lt : Proof Γ (.lt x s))
    (hx : Proof Γ ((indexed R L).inst x)) :
    Proof Γ (packedDigits s (Laver.Arith.next L) R) := by
  have q := readAppended hs v.fst lt
  refine putDigits (M := Block.append s M L x)
    (.pair (appendBound v.fst lt) (Path.nextBelow L _ (preserveLower hs v x) ?_))
  rw [readableInst]
  apply Proof.exI x
  simp only [Form.inst, Form.and, Form.sub, readSub, Term.sub, unplug]
  exact .pair lt (.pair hx q)

theorem extendSpec (hs : Proof Γ (.lt (num 0) s)) (v : Proof Γ (digitSpec s L M R))
    (f : Proof Γ (.ex (.and (.lt (var 0) s.lift) (indexed R L)))) :
    Proof Γ (packedDigits s (Laver.Arith.next L) R) := by
  let p := Form.and (.lt (var 0) s.lift) (indexed R L)
  have k := Proof.here p (raiseCtx Γ)
  have t := shiftProof v
  simp only [Form.lift, digitSpecSub, shiftEq] at t
  apply Proof.exE (p := p) f
  rw [packedLift]
  apply appendDigit (R := raiseRel R) (L := L.lift) ((shiftLess hs).more p) (t.more p) k.fst
  rw [indexedLift, currentInst]
  exact k.snd

theorem extendPacked (hs : Proof Γ (.lt (num 0) s)) (v : Proof Γ (packedDigits s L R))
    (f : Proof Γ (.ex (.and (.lt (var 0) s.lift) (indexed R L)))) :
    Proof Γ (packedDigits s (Laver.Arith.next L) R) := by
  let p := digitSpec s.lift L.lift (var 0) (raiseRel R)
  have t := shiftProof f
  simp only [Form.lift, Form.ex, Form.and, Form.sub, Term.sub, upTerm, shiftEq] at t
  apply Proof.exE (p := p) v
  rw [packedLift]
  apply extendSpec ((shiftLess hs).more p) (Proof.here p _)
  rw [indexedLift]
  exact t.more p

theorem collectDigits (s L : Term n) (R : Form (n+2))
    (hs : Proof Γ (.lt (num 0) s)) (f : Proof Γ (totalDigits s L R)) :
    Proof Γ (packedDigits s L R) := by
  let p := packedDigits s.lift (var 0) (raiseRel R)
  have seed : Proof Γ (p.inst (num 0)) := by
    simp only [p, Form.inst, packedSub, Term.sub, unplug, raiseRelPlug]
    exact putDigits (M := num 0) (.pair (posPow hs _) (Path.noHops _))
  have step : Proof Γ (stays L p) := by
    let b := Form.lt (var 0) L.lift
    have k := (f.fresh.more b).mp (Proof.here b _)
    apply Proof.gen
    apply Proof.intro
    apply Proof.intro
    simp only [p, packedSub, Term.sub, skeep, raiseRelSucc]
    apply extendPacked (L := var 0) (((shiftLess hs).more b).more p) (Proof.here p _)
    rw [indexedHere]
    exact k.more p
  have e := ((propagate L p).closed.mp seed).mp step
  simp only [p, Form.inst, packedSub, Term.sub, unplug, raiseRelPlug] at e
  exact e

end LTF.D.Internal.Full
