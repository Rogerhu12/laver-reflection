import LTF.D.Motion

/-! Test strict increase along exactly the input coordinates visited by
an orbit. No universal motion hypothesis for other inputs is needed. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Block (readSub)
open LTF.D.Internal.Path (crossing hop destination walk)
open LTF.D.Internal.Coordinates (readings pairAt withWitness adjacentLt shiftColumn)
open LTF.D.Internal.Supply (column orbit)

variable {n m : Nat} {Γ : Context n} {s M B H i x y : Term n}

def testAt (s M B i : Term n) : Form n :=
  .all (.imp (readF s.lift B.lift i.lift (var 0))
    (divisible s.lift M.lift (num 1) (var 0)))

def tests (H s M B : Term n) : Form n :=
  below H (testAt s.lift M.lift B.lift (var 0))

theorem testSub (s M B i : Term n) (σ : Laver.Arith.Sub n m) :
    (testAt s M B i).sub σ = testAt (s.sub σ) (M.sub σ) (B.sub σ) (i.sub σ) := by
  simp only [testAt, Form.sub, readSub, divisibleSub, Term.sub, upTerm] <;> rfl

theorem testLift (s M B i : Term n) :
    (testAt s M B i).lift = testAt s.lift M.lift B.lift i.lift := by
  simp only [Form.lift, testSub, shiftEq]

theorem raiseTest (h : Proof Γ (testAt s M B i)) :
    Proof (raiseCtx Γ) (testAt s.lift M.lift B.lift i.lift) := by
  rw [← testLift]
  exact shiftProof h

theorem readTest (h : Proof Γ (testAt s M B i)) (r : Proof Γ (readF s B i x)) :
    Proof Γ (divisible s M (num 1) x) := by
  have k := h.spec x
  simp only [Form.inst, Form.sub, readSub, divisibleSub, Term.sub, unplug] at k
  exact k.mp r

theorem putTest (r : Proof Γ (readF s B i x)) (d : Proof Γ (divisible s M (num 1) x)) :
    Proof Γ (testAt s M B i) := by
  let p := readF s.lift B.lift i.lift (var 0)
  have e := functionalRead _ _ _ _ _ ((shiftRead r).more p) (Proof.here p _)
  have k := Proof.replace (divisible s.lift.lift M.lift.lift (num 1) (var 0)) e
  simp only [Form.inst, divisibleSub, Term.sub, unplug] at k
  have z := shiftProof d
  simp only [Form.lift, divisibleSub, Term.sub, shiftEq] at z
  exact .gen (.intro (k (z.more p)))

theorem fromCrossing (h : Proof Γ (testAt s M B i))
    (c : Proof Γ (crossing s B s M i x y)) : Proof Γ (readings s B i x y) :=
  .pair c.fst (.pair c.snd.fst (byDivisibility (readTest h c.fst) c.snd.snd))

theorem strictHop (h : Proof Γ (testAt s M B i)) (r : Proof Γ (hop s B s M i)) :
    Proof Γ (pairAt s B i) := by
  let p := destination s.lift B.lift s.lift M.lift i.lift (var 0)
  let q := crossing s.lift.lift B.lift.lift s.lift.lift M.lift.lift i.lift.lift (var 1) (var 0)
  apply withWitness (p := p) r
  apply withWitness (p := q) (Proof.here p (raiseCtx Γ))
  exact fromCrossing (x := var 1) (y := var 0)
    ((raiseTest ((raiseTest h).more p)).more q) (.here q _)

theorem toColumn (w : Proof Γ (walk s B s M H)) (t : Proof Γ (tests H s M B)) :
    Proof Γ (column H s B) := by
  let b := Form.lt (var 0) H.lift
  have h := (t.fresh.more b).mp (.here _ _)
  have j := (w.snd.fresh.more b).mp (.here _ _)
  exact .gen (.intro (strictHop h j))

theorem testCrossing (c : Proof Γ (crossing s B s M i x y))
    (lt : Proof Γ (.lt x y)) : Proof Γ (testAt s M B i) := by
  have a : Proof Γ (actionF s M (num 1) x y) := c.snd.snd
  have h := shiftProof a
  rw [Coordinates.actionLift] at h
  let p := Step.C (two s.lift) M.lift (num 1) (two x.lift) (var 0)
  have k := readValue (h.more p) (Proof.here p _)
  exact putTest c.fst (.gen (.intro (higher ((shiftLess lt).more p) k)))

theorem testHop (h : Proof Γ (column H s B)) (b : Proof Γ (.lt i H))
    (r : Proof Γ (hop s B s M i)) : Proof Γ (testAt s M B i) := by
  let p := destination s.lift B.lift s.lift M.lift i.lift (var 0)
  let q := crossing s.lift.lift B.lift.lift s.lift.lift M.lift.lift i.lift.lift (var 1) (var 0)
  apply Proof.exE (p := p) r
  rw [testLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [testLift]
  have c := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  have k := ((shiftColumn ((shiftColumn h).more p)).more q)
  have l := ((shiftLess ((shiftLess b).more p)).more q)
  exact testCrossing c (adjacentLt k l c.fst c.snd.fst)

theorem ofColumn (w : Proof Γ (walk s B s M H)) (h : Proof Γ (column H s B)) :
    Proof Γ (tests H s M B) := by
  let b := Form.lt (var 0) H.lift
  have j := (w.snd.fresh.more b).mp (.here _ _)
  exact .gen (.intro (testHop ((shiftColumn h).more b) (.here b _) j))

def columnRule (H s M B : Term n) : Form n :=
  .imp (orbit H s M B) (.iff (column H s B) (tests H s M B))

theorem columnOpen (H s M B : Term n) : Proof [] (columnRule H s M B) := by
  have w := Proof.here (walk s B s M H) []
  exact .intro (.pair (.intro (ofColumn (w.more (column H s B)) (.here _ _)))
    (.intro (toColumn (w.more (tests H s M B)) (.here _ _))))

def columnSentence : Form 0 :=
  close (columnRule (var 3) (var 2) (var 1) (var 0) : Form 4)

theorem columnProof : PA columnSentence :=
  closeProof (n := 4) (columnOpen (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Exact
