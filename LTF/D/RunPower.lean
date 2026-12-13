import LTF.D.RunShift

/-! A power row in PA. The exponent and all indices are terms of the
object language. Composing rows retains the full fixed interval. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Supply (column tableOK)
open LTF.D.Internal.Coordinates (shiftColumn withWitness)
open LTF.D.Internal.Step (composition composeRows)

variable {n m : Nat} {Γ : Context n} {K s M B j q t a b : Term n}

def shiftRow (K s M B j q t a : Term n) : Form n :=
  .and (.lt a (two s)) (.and (fixesF s M a t) (shifts K s M B j q a))

def powerRow (K s M B j q t : Term n) : Form n :=
  .ex (shiftRow K.lift s.lift M.lift B.lift j.lift q.lift t.lift (var 0))

theorem shiftRowSub (K s M B j q t a : Term n) (σ : Laver.Arith.Sub n m) :
    (shiftRow K s M B j q t a).sub σ = shiftRow (K.sub σ) (s.sub σ) (M.sub σ)
      (B.sub σ) (j.sub σ) (q.sub σ) (t.sub σ) (a.sub σ) := by
  simp only [shiftRow, Form.and, Form.sub, two, Term.sub, fixesSub, shiftsSub]

theorem powerRowSub (K s M B j q t : Term n) (σ : Laver.Arith.Sub n m) :
    (powerRow K s M B j q t).sub σ = powerRow (K.sub σ) (s.sub σ) (M.sub σ)
      (B.sub σ) (j.sub σ) (q.sub σ) (t.sub σ) := by
  simp only [powerRow, Form.ex, Form.sub, shiftRowSub, Term.sub, upTerm] <;> rfl

theorem raiseShiftRow (h : Proof Γ (shiftRow K s M B j q t a)) :
    Proof (raiseCtx Γ) (shiftRow K.lift s.lift M.lift B.lift j.lift q.lift t.lift a.lift) := by
  have k := shiftProof h
  simp only [Form.lift, shiftRowSub, shiftEq] at k
  exact k

theorem putPower (h : Proof Γ (shiftRow K s M B j q t a)) :
    Proof Γ (powerRow K s M B j q t) := by
  apply Proof.exI a
  simp only [Form.inst, shiftRowSub, Term.sub, unplug]
  exact h

theorem powerZero (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ht : Proof Γ (.neg (.lt s t))) (K B j : Term n) :
    Proof Γ (powerRow K s M B j (num 0) t) := by
  have h := fixedBelow levels f (powPos s) ht
    (divIntro (num 0) (sym (.base (.mul0 (two t)))))
  exact putPower (a := num 0)
    (.pair (powPos s) (.pair h (zeroShifts (identityFixes levels f) K B j)))

theorem powerExtend (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column K s B)) (l : Proof Γ (shiftRow K s M B j (num 1) t a))
    (r : Proof Γ (shiftRow K s M B j q t b)) :
    Proof Γ (powerRow K s M B j (Laver.Arith.next q) t) := by
  let p := Form.and (.lt (var 0) (two s.lift))
    (composition (two s.lift) M.lift a.lift b.lift (var 0))
  have k := Proof.here p (raiseCtx Γ)
  have g := (raiseShiftRow l).more p
  have h := (raiseShiftRow r).more p
  have d : RunStep (p :: raiseCtx Γ) K.lift s.lift M.lift B.lift j.lift q.lift
      a.lift b.lift (var 0) :=
    ⟨(raiseLevels levels).more p, (Path.raiseOK f).more p, (shiftColumn u).more p,
      g.fst, h.fst, k.snd, g.snd.snd, h.snd.snd⟩
  have cut := composeFixes d.levels d.table d.ha d.hb d.comp g.snd.fst h.snd.fst
  exact withWitness (p := p) (composeRows f.snd.snd.snd f.snd.fst l.fst r.fst)
    (.pair k.fst (.pair cut d.result))

theorem powerNext (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column K s B)) (l : Proof Γ (shiftRow K s M B j (num 1) t a))
    (r : Proof Γ (powerRow K s M B j q t)) :
    Proof Γ (powerRow K s M B j (Laver.Arith.next q) t) := by
  let p := shiftRow K.lift s.lift M.lift B.lift j.lift q.lift t.lift (var 0)
  apply Proof.exE (p := p) r
  simp only [Form.lift, powerRowSub, Laver.Arith.next, Term.sub, shiftEq]
  exact powerExtend ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftColumn u).more p) ((raiseShiftRow l).more p) (Proof.here p _)

theorem powerAll (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column K s B)) (ht : Proof Γ (.neg (.lt s t)))
    (l : Proof Γ (shiftRow K s M B j (num 1) t a)) :
    Proof Γ (.all (powerRow K.lift s.lift M.lift B.lift j.lift (var 0) t.lift)) := by
  let p := powerRow K.lift s.lift M.lift B.lift j.lift (var 0) t.lift
  refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
  · simp only [p, Form.inst, powerRowSub, Term.sub, unplug]
    exact powerZero levels f ht K B j
  · simp only [p, powerRowSub, Term.sub, skeep]
    exact powerNext (q := var 0) ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
      ((shiftColumn u).more p) ((raiseShiftRow l).more p) (Proof.here p _)

theorem powerAt (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column K s B)) (ht : Proof Γ (.neg (.lt s t)))
    (l : Proof Γ (shiftRow K s M B j (num 1) t a)) (q : Term n) :
    Proof Γ (powerRow K s M B j q t) := by
  have k := (powerAll levels f u ht l).spec q
  simp only [Form.inst, powerRowSub, Term.sub, unplug] at k
  exact k

def powerRule (K s M B j t a : Term n) : Form n :=
  .imp (tableOK s M) (.imp (column K s B) (.imp (.neg (.lt s t))
    (.imp (shiftRow K s M B j (num 1) t a)
      (.all (powerRow K.lift s.lift M.lift B.lift j.lift (var 0) t.lift)))))

theorem powerOpen (K s M B j t a : Term n) :
    Proof [allLevels n] (powerRule K s M B j t a) := by
  let f := tableOK s M
  let u := column K s B
  let h := Form.neg (.lt s t)
  let l := shiftRow K s M B j (num 1) t a
  have v := Proof.here (allLevels n) []
  have g := Proof.here f [allLevels n]
  have k := Proof.here u [f, allLevels n]
  have r := Proof.here h [u, f, allLevels n]
  exact .intro (.intro (.intro (.intro (powerAll ((((v.more f).more u).more h).more l)
    (((g.more u).more h).more l) ((k.more h).more l) (r.more l) (.here l _)))))

def powerSentence : Form 0 := .imp ltSentence (close
  (powerRule (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 7))

theorem powerProof : PA powerSentence :=
  closeLevels (n := 7) (powerOpen (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Exact
