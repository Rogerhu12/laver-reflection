import LTF.D.Reach

/-! Finite collection in the object calculus. The relation has the output
in slot 0, the index in slot 1 and the original parameters in higher slots.
The relation may have several outputs at one index. -/
namespace LTF.D.Internal.Block

open Laver.Arith
open Laver.Arith.Term (var num pow)
open LTF.D.Internal.Supply (composed composedUp)

variable {n m : Nat} {Γ : Context n}
variable {h L M i x : Term n} {R : Form (n+2)}

def raiseRel (R : Form (n+2)) := R.sub (Sub.shift n).up.up

def totalDigits (h L : Term n) (R : Form (n+2)) :=
  below L (.ex (.and (.lt (var 0) h.lift.lift) R))

def readable (h M : Term n) (R : Form (n+2)) : Form (n+1) :=
  .ex (.and (.lt (var 0) h.lift.lift) (.and R
    (readF (Laver.Arith.next h.lift.lift) M.lift.lift (var 1) (var 0))))

def digitSpec (h L M : Term n) (R : Form (n+2)) : Form n :=
  .and (.lt M (pow (Laver.Arith.next h) L)) (below L (readable h M R))

def packedDigits (h L : Term n) (R : Form (n+2)) : Form n :=
  .ex (digitSpec h.lift L.lift (var 0) (raiseRel R))

def indexed (R : Form (n+2)) (i : Term n) := R.sub (Sub.plug i).up

theorem raiseRelSub (R : Form (n+2)) (σ : Laver.Arith.Sub n m) :
    (raiseRel R).sub σ.up.up.up = raiseRel (R.sub σ.up.up) := by
  unfold raiseRel
  rw [composed, composed]
  simp only [composedUp]
  have e : (fun j => (Sub.shift n j).sub σ.up) =
      (fun j => (σ j).sub (Sub.shift m)) := by
    funext j
    simp [Sub.shift, Term.sub, Sub.up, shiftEq]
  rw [e]

theorem raiseRelPlug (R : Form (n+2)) (i : Term n) :
    (raiseRel R).sub (Sub.plug i).up.up = R :=
  cancelForm R (Sub.shift n).up.up (Sub.plug i).up.up
    (cancelUp _ _ (cancelUp _ _ (by intro j; simp [Sub.shift, Term.sub, Sub.plug])))

theorem raiseRelSucc (R : Form (n+2)) :
    (raiseRel R).sub (succSub n).up.up = raiseRel R := by
  unfold raiseRel
  rw [composed]
  simp only [composedUp]
  have e : (fun j => (Sub.shift n j).sub (succSub n)) = Sub.shift n := by
    funext j
    simp [Sub.shift, Term.sub, succSub]
  rw [e]

theorem indexedLift (R : Form (n+2)) (i : Term n) :
    indexed (raiseRel R) i.lift = (indexed R i).sub (Sub.shift n).up := by
  unfold indexed raiseRel
  rw [composed, composed]
  simp only [composedUp]
  have e : (fun j => ((Sub.shift n).up j).sub (Sub.plug i.lift)) =
      (fun j => (Sub.plug i j).sub (Sub.shift n)) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · change i.lift = i.sub (Sub.shift n)
      exact (shiftEq _).symm
    · simp [Sub.up, Sub.shift, Term.lift, Term.sub, Sub.plug]
  rw [e]

theorem digitSpecSub (h L M : Term n) (R : Form (n+2)) (σ : Laver.Arith.Sub n m) :
    (digitSpec h L M R).sub σ =
      digitSpec (h.sub σ) (L.sub σ) (M.sub σ) (R.sub σ.up.up) := by
  simp only [digitSpec, readable, below, Form.and, Form.ex, Form.sub,
    readSub, Term.sub, Laver.Arith.next, upTerm] <;> rfl

theorem packedSub (h L : Term n) (R : Form (n+2)) (σ : Laver.Arith.Sub n m) :
    (packedDigits h L R).sub σ = packedDigits (h.sub σ) (L.sub σ) (R.sub σ.up.up) := by
  simp only [packedDigits, Form.ex, Form.sub, digitSpecSub, upTerm, Term.sub, raiseRelSub] <;> rfl

theorem packedLift (h L : Term n) (R : Form (n+2)) :
    (packedDigits h L R).lift = packedDigits h.lift L.lift (raiseRel R) := by
  simp only [Form.lift, packedSub, shiftEq, raiseRel]

theorem putDigits (v : Proof Γ (digitSpec h L M R)) : Proof Γ (packedDigits h L R) := by
  apply Proof.exI M
  simp only [Form.inst, digitSpecSub, Term.sub, unplug, raiseRelPlug]
  exact v

theorem getDigit (v : Proof Γ (digitSpec h L M R)) (lt : Proof Γ (.lt i L)) :
    Proof Γ (.ex (.and (.lt (var 0) h.lift) (.and (indexed R i)
      (readF (Laver.Arith.next h.lift) M.lift i.lift (var 0))))) := by
  have r := specializeBelow v.snd lt
  simp only [readable, Form.inst, Form.ex, Form.and, Form.sub, readSub, Term.sub,
    upTerm, unplug, Laver.Arith.next] at r
  exact r

theorem indexedHere (R : Form (n+2)) : indexed (raiseRel R) (var 0) = R := by
  refine cancelForm R (Sub.shift n).up.up (Sub.plug (var 0)).up (cancelUp _ _ ?_)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [Sub.up, Sub.shift, Term.lift, Term.sub, Sub.plug]

theorem digitBasePos (h : Term n) : Proof Γ (.lt (num 0) (Laver.Arith.next h)) :=
  ltOfNotGt (selfNext _) (.negI ((cancelSuccLt _ _).closed.mp (.here _ _)) (notLtZero _))

theorem preserveLower (v : Proof Γ (digitSpec h L M R)) (x : Term n) :
    Proof Γ (below L (readable h (append (Laver.Arith.next h) M L x) R)) := by
  let b := Form.lt (var 0) L.lift
  let p := Form.and (.lt (var 0) h.lift.lift) (.and R
    (readF (Laver.Arith.next h.lift.lift) M.lift.lift (var 1) (var 0)))
  have k := (v.snd.fresh.more b).mp (Proof.here b _)
  have prev := Proof.here p (raiseCtx (b :: raiseCtx Γ))
  have lt := (shiftLess (Proof.here b (raiseCtx Γ))).more p
  have keep := preserveRead (digitBasePos h.lift.lift) prev.snd.snd lt x.lift.lift
  apply Proof.gen
  apply Proof.intro
  apply Proof.exE (p := p) k
  exact repack (.pair prev.fst (.pair prev.snd.fst keep))

theorem readableInst (h M i : Term n) (R : Form (n+2)) :
    (readable h M R).inst i = .ex (.and (.lt (var 0) h.lift) (.and (indexed R i)
      (readF (Laver.Arith.next h.lift) M.lift i.lift (var 0)))) := by
  simp only [readable, indexed, Form.inst, Form.ex, Form.and, Form.sub, readSub,
    upTerm, Term.sub, unplug, Laver.Arith.next] <;> rfl

theorem appendDigit (v : Proof Γ (digitSpec h L M R)) (lt : Proof Γ (.lt x h))
    (hx : Proof Γ ((indexed R L).inst x)) :
    Proof Γ (packedDigits h (Laver.Arith.next L) R) := by
  have b := ltTrans lt (selfNext h)
  have q := readAppended (digitBasePos h) v.fst b
  refine putDigits (M := append (Laver.Arith.next h) M L x)
    (.pair (appendBound v.fst b) (Path.nextBelow L _ (preserveLower v x) ?_))
  rw [readableInst]
  apply Proof.exI x
  simp only [Form.inst, Form.and, Form.sub, readSub, Term.sub, unplug, Laver.Arith.next]
  exact .pair lt (.pair hx q)

theorem extendSpec (v : Proof Γ (digitSpec h L M R))
    (f : Proof Γ (.ex (.and (.lt (var 0) h.lift) (indexed R L)))) :
    Proof Γ (packedDigits h (Laver.Arith.next L) R) := by
  let p := Form.and (.lt (var 0) h.lift) (indexed R L)
  have k := Proof.here p (raiseCtx Γ)
  have t := shiftProof v
  simp only [Form.lift, digitSpecSub, shiftEq] at t
  apply Proof.exE (p := p) f
  rw [packedLift]
  apply appendDigit (R := raiseRel R) (L := L.lift) (t.more p) k.fst
  rw [indexedLift, currentInst]
  exact k.snd

theorem extendPacked (v : Proof Γ (packedDigits h L R))
    (f : Proof Γ (.ex (.and (.lt (var 0) h.lift) (indexed R L)))) :
    Proof Γ (packedDigits h (Laver.Arith.next L) R) := by
  let p := digitSpec h.lift L.lift (var 0) (raiseRel R)
  have t := shiftProof f
  simp only [Form.lift, Form.ex, Form.and, Form.sub, Term.sub, upTerm, shiftEq] at t
  apply Proof.exE (p := p) v
  rw [packedLift]
  apply extendSpec (Proof.here p _)
  rw [indexedLift]
  exact t.more p

theorem collectDigits (h L : Term n) (R : Form (n+2)) (f : Proof Γ (totalDigits h L R)) :
    Proof Γ (packedDigits h L R) := by
  let p := packedDigits h.lift (var 0) (raiseRel R)
  have seed : Proof Γ (p.inst (num 0)) := by
    simp only [p, Form.inst, packedSub, Term.sub, unplug, raiseRelPlug]
    exact putDigits (M := num 0) (.pair (posPow (digitBasePos h) _) (Path.noHops _))
  have step : Proof Γ (stays L p) := by
    let b := Form.lt (var 0) L.lift
    have k := (f.fresh.more b).mp (Proof.here b _)
    apply Proof.gen
    apply Proof.intro
    apply Proof.intro
    simp only [p, packedSub, Term.sub, skeep, raiseRelSucc]
    apply extendPacked (L := var 0) (Proof.here p _)
    rw [indexedHere]
    exact k.more p
  have e := ((propagate L p).closed.mp seed).mp step
  simp only [p, Form.inst, packedSub, Term.sub, unplug, raiseRelPlug] at e
  exact e

end LTF.D.Internal.Block
