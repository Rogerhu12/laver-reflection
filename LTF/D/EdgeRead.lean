import LTF.D.PackCoordinates

/-! Extract the strict gap and the witness family from an actual edge.
All supplied endpoints are checked against the digits used by the edge. -/
namespace LTF.D.Internal.Coordinates

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Block
open LTF.D.Internal.Supply (edge)
open LTF.D.Internal.Step (C entrySub)
open LTF.D.Internal.Projection (valueSub)

variable {n m : Nat} {Γ : Context n} {s H M U V a t b : Term n}

theorem actionSub (s M P a b : Term n) (σ : Laver.Arith.Sub n m) :
    (actionF s M P a b).sub σ =
    actionF (s.sub σ) (M.sub σ) (P.sub σ) (a.sub σ) (b.sub σ) := by
  change (Form.and (.lt a s) (.ex (.and (C (two s.lift) M.lift P.lift (two a.lift) (var 0))
    (valueF s.lift b.lift (var 0))))).sub σ = _
  simp only [Form.and, Form.ex, Form.sub, entrySub, valueSub, Term.sub, upTerm, two] <;> rfl

theorem fixedSub (s M a : Term n) (σ : Laver.Arith.Sub n m) :
    (fixedRow s M a).sub σ.up = fixedRow (s.sub σ) (M.sub σ) (a.sub σ) := by
  simp only [fixedRow, Form.and, fixesF, below, fixBody, Form.sub, actionSub,
    Term.sub, two, upTerm] <;> rfl

theorem fixedShift (s M a : Term n) :
    (fixedRow s M a).sub (Sub.shift n).up = fixedRow s.lift M.lift a.lift := by
  simp only [fixedSub, shiftEq]

def family : Form 6 := witnessesF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)

def assign (H s M a U V : Term n) : Laver.Arith.Sub 6 n := fun i =>
  if i.val = 0 then V else if i.val = 1 then U else if i.val = 2 then a
  else if i.val = 3 then M else if i.val = 4 then s else H

theorem familyInst (H s M a U V : Term n) :
    family.sub (assign H s M a U V) = witnessesF H s M a U V := by
  rw [witnessesF, fixedShift]
  rfl

theorem familySub (H s M a U V : Term n) (σ : Laver.Arith.Sub n m) :
    (witnessesF H s M a U V).sub σ =
    witnessesF (H.sub σ) (s.sub σ) (M.sub σ) (a.sub σ) (U.sub σ) (V.sub σ) := by
  rw [← familyInst H s M a U V,
    ← familyInst (H.sub σ) (s.sub σ) (M.sub σ) (a.sub σ) (U.sub σ) (V.sub σ),
    Supply.composed]
  apply congrArg (fun f : Laver.Arith.Sub 6 m => family.sub f)
  funext i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with h|h|h|h|h|h <;>
    subst i <;> rfl

theorem familyLift (H s M a U V : Term n) :
    (witnessesF H s M a U V).lift =
    witnessesF H.lift s.lift M.lift a.lift U.lift V.lift := by
  simp only [Form.lift, familySub, shiftEq]

theorem changeHead {x : Term n} (h : Proof Γ (witnessesF H s M a U V))
    (e : Proof Γ (.eq a x)) : Proof Γ (witnessesF H s M x U V) := by
  have k := Proof.replace (witnessesF H.lift s.lift M.lift (var 0) U.lift V.lift) e
  simp only [Form.inst, familySub, Term.sub, unplug] at k
  exact k h

def front (s V b : Term n) :=
  Form.ex (.and (readF s.lift V.lift (num 0) (var 0)) (.lt b.lift (var 0)))

def edgeBody (H s M U V a b : Term n) :=
  Form.and (readF s U (num 0) a) (.and (readF s U H b)
    (.and (front s V b) (witnessesF H s M a U V)))

def edgeRest (H s M U V a : Term n) : Form n :=
  .ex (edgeBody H.lift s.lift M.lift U.lift V.lift a.lift (var 0))

theorem edgeGap (h : Proof Γ (edge H s M U V))
    (hb : Proof Γ (readF s U H b)) (ht : Proof Γ (readF s V (num 0) t)) :
    Proof Γ (.lt b t) := by
  let p := edgeRest H.lift s.lift M.lift U.lift V.lift (var 0)
  let q := edgeBody H.lift.lift s.lift.lift M.lift.lift U.lift.lift V.lift.lift (var 1) (var 0)
  apply Proof.exE (p := p) h
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  have k := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  have e := functionalRead _ _ _ _ _ ((shiftRead ((shiftRead hb).more p)).more q) k.snd.fst
  let r := Form.and (readF s.lift.lift.lift V.lift.lift.lift (num 0) (var 0))
    (.lt (var 1) (var 0))
  apply Proof.exE (p := r) k.snd.snd.fst
  have y := Proof.here r (raiseCtx (q :: raiseCtx (p :: raiseCtx Γ)))
  have f := functionalRead _ _ _ _ _ y.fst
    ((shiftRead ((shiftRead ((shiftRead ht).more p)).more q)).more r)
  simp only [Form.lift, Form.sub, shiftEq]
  exact rightLt (leftLt ((shiftEqual e).more r) y.snd) f

theorem edgeWitnesses (h : Proof Γ (edge H s M U V))
    (ha : Proof Γ (readF s U (num 0) a)) : Proof Γ (witnessesF H s M a U V) := by
  let p := edgeRest H.lift s.lift M.lift U.lift V.lift (var 0)
  let q := edgeBody H.lift.lift s.lift.lift M.lift.lift U.lift.lift V.lift.lift (var 1) (var 0)
  apply Proof.exE (p := p) h
  rw [familyLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [familyLift]
  have k := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  have e := functionalRead _ _ _ _ _ k.fst ((shiftRead ((shiftRead ha).more p)).more q)
  exact changeHead k.snd.snd.snd e

end LTF.D.Internal.Coordinates
