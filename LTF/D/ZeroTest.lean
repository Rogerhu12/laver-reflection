import LTF.D.Motion

/-! A zero in the smaller table is equivalent to divisibility of the
corresponding entry of the larger table. The witnesses in the paired
projection provide range and existence in both directions. -/
namespace LTF.D.Internal.Projection

open Laver.Arith
open Laver.Arith.Term (num var mul)
open LTF.D.Internal.Step

variable {n : Nat} {Γ : Context n} {d Z : Term n}
variable {t : Tables n} {a b x : Address n}

theorem multipleOfZero (h : Proof Γ (residue d Z (num 0))) : Proof Γ (dividesF d Z) := by
  apply Proof.exE h
  rw [divLift]
  exact divIntro (var 0) (tr (.here _ _) (zeroPlus (mul d.lift (var 0))))

def highMultiple (t : Tables n) (a b : Address n) : Form n :=
  .all (.imp (C t.D.lift t.N.lift a.hi.lift b.hi.lift (var 0))
    (dividesF t.d.lift (var 0)))

theorem shiftMultiple (h : Proof Γ (highMultiple t a b)) :
    Proof (raiseCtx Γ) (highMultiple t.lift a.lift b.lift) := by
  have k := shiftProof h
  simp only [highMultiple, Form.lift, Form.sub, entrySub, dividesF, Form.ex,
    Term.sub, upTerm, shiftEq] at k
  exact k

theorem useMultiple (h : Proof Γ (highMultiple t a b))
    (c : Proof Γ (C t.D t.N a.hi b.hi Z)) : Proof Γ (dividesF t.d Z) := by
  have k := h.spec Z
  simp only [Form.inst, Form.sub, entrySub, dividesF, Form.ex, Term.sub,
    upTerm, unplug] at k
  exact k.mp c

theorem highOfLow (g : Proof Γ (ground t)) (l : Proof Γ (link t a))
    (r : Proof Γ (link t b)) (c : Proof Γ (C t.d t.M a.lo b.lo (num 0))) :
    Proof Γ (highMultiple t a b) := by
  let p := C t.D.lift t.N.lift a.hi.lift b.hi.lift (var 0)
  have q := project (t := t.lift) (a := a.lift) (b := b.lift)
    ((shiftGround g).more p) ((shiftLink l).more p) ((shiftLink r).more p)
    ((raiseEntry c).more p) (Proof.here p _)
  exact .gen (.intro (multipleOfZero q))

theorem extractLow (h : Proof Γ (highMultiple t a b)) (g : Proof Γ (ground t))
    (v : Proof Γ (cells t a b x)) : Proof Γ (C t.d t.M a.lo b.lo (num 0)) := by
  have e := residueOfDvd (useMultiple h v.snd.snd)
  have u := residueUnique v.fst.fst (zeroInside g.snd.snd.fst) v.fst.snd.snd e
  exact moveEntry v.snd.fst u

theorem lowOfHigh (g : Proof Γ (ground t)) (l : Proof Γ (link t a))
    (r : Proof Γ (link t b)) (h : Proof Γ (highMultiple t a b)) :
    Proof Γ (C t.d t.M a.lo b.lo (num 0)) := by
  let p := upper t.lift a.lift b.lift (var 0)
  let j : Address (n+2) := ⟨var 1, var 0⟩
  let q := cells t.lift.lift a.lift.lift b.lift.lift j
  apply Proof.exE (p := p) (projectPair g l r)
  rw [entryLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [entryLift]
  exact extractLow (t := t.lift.lift) (a := a.lift.lift) (b := b.lift.lift) (x := j)
    ((shiftMultiple ((shiftMultiple h).more p)).more q)
    ((shiftGround ((shiftGround g).more p)).more q) (.here q _)

theorem zeroTest (g : Proof Γ (ground t)) (l : Proof Γ (link t a))
    (r : Proof Γ (link t b)) :
    Proof Γ (.iff (C t.d t.M a.lo b.lo (num 0)) (highMultiple t a b)) := by
  let p := C t.d t.M a.lo b.lo (num 0)
  let q := highMultiple t a b
  exact .pair (.intro (highOfLow (g.more p) (l.more p) (r.more p) (.here _ _)))
    (.intro (lowOfHigh (g.more q) (l.more q) (r.more q) (.here _ _)))

end LTF.D.Internal.Projection
