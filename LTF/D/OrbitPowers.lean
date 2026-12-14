import LTF.D.RunPower
import LTF.D.StrictBase

/-! Apply internal iteration to the actual row-one orbit. Keep the
original last pair and its admission test in the same witnesses. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (column tableOK)
open LTF.D.Internal.Coordinates (actCongr actionLift withWitness)
open LTF.D.Internal.Path (walk crossing destination transitionAt height)

variable {n : Nat} {Γ : Context n} {s M B K i x y k : Term n}

theorem raiseRun (h : Proof Γ (walk s B s M K)) :
    Proof (raiseCtx Γ) (walk s.lift B.lift s.lift M.lift K.lift) := by
  have z := shiftProof h
  simp only [Form.lift, Path.walkSub, shiftEq] at z
  exact z

theorem orbitAction (h : Proof Γ (walk s B s M K)) (b : Proof Γ (.lt i K))
    (l : Proof Γ (readF s B i x)) (r : Proof Γ (readF s B (Laver.Arith.next i) y)) :
    Proof Γ (actionF s M (num 1) x y) := by
  let p := destination s.lift B.lift s.lift M.lift i.lift (var 0)
  let q := crossing s.lift.lift B.lift.lift s.lift.lift M.lift.lift i.lift.lift (var 1) (var 0)
  apply Proof.exE (p := p) (transitionAt h b)
  rw [actionLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [actionLift]
  have w := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  exact actCongr w.snd.snd
    (functionalRead _ _ _ _ _ w.fst ((shiftRead ((shiftRead l).more p)).more q))
    (functionalRead _ _ _ _ _ w.snd.fst ((shiftRead ((shiftRead r).more p)).more q))

theorem firstShift (h : Proof Γ (walk s B s M K)) :
    Proof Γ (shifts K s M B (num 0) (num 1) (num 1)) := by
  let p := runInput K.lift.lift.lift s.lift.lift.lift B.lift.lift.lift
    (num 0) (num 1) (var 2) (var 1) (var 0)
  have w := (raiseRun (raiseRun (raiseRun h))).more p
  have e := Proof.here p (raiseCtx (raiseCtx (raiseCtx Γ)))
  have l := (cancelSuccLt (var 2) K.lift.lift.lift).closed.mp e.snd.fst
  exact .gen (.gen (.gen (.intro (orbitAction w l e.snd.snd.fst e.snd.snd.snd))))

def walkPowers (K s M B : Term n) : Form n :=
  .all (powerRow K.lift s.lift M.lift B.lift (num 0) (var 0) (num 0))

theorem allOrbitPowers (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column K s B)) (w : Proof Γ (walk s B s M K)) :
    Proof Γ (walkPowers K s M B) :=
  powerAll (a := num 1) (j := num 0) levels f u (notLtZero s)
    (.pair f.snd.fst (.pair (Path.noHops _) (firstShift w)))

def poweredBase (k s M : Term n) : Form n :=
  .and (tableOK s M) (.ex (.and (baseColumn k.lift s.lift M.lift (var 0))
    (walkPowers (height k.lift) s.lift M.lift (var 0))))

theorem basePowers (levels : Proof Γ (allLevels n)) (h : Proof Γ (baseAt k s M)) :
    Proof Γ (poweredBase k s M) := by
  let p := baseColumn k.lift s.lift M.lift (var 0)
  have v := Proof.here p (raiseCtx Γ)
  have w : Proof (p :: raiseCtx Γ) (walk s.lift (var 0) s.lift M.lift (height k.lift)) :=
    v.fst.fst.snd.snd.fst
  have r := allOrbitPowers ((raiseLevels levels).more p) ((Path.raiseOK h.fst).more p)
    v.snd.fst w
  exact .pair h.fst (withWitness (p := p) h.snd (.pair v r))

def poweredSentence : Form 0 :=
  .imp ltSentence (.all (.ex (.ex (poweredBase (var 2) (var 1) (var 0)))))

theorem poweredBaseProof : PA poweredSentence := by
  apply Proof.intro
  apply Proof.gen
  let p := baseAt (var 2 : Term 3) (var 1) (var 0)
  have u := raiseLevels ((levelsProof.more ltSentence).mp (.here _ _))
  have h := ((baseProof.more ltSentence).mp (.here _ _)).fresh
  apply withWitness (p := .ex p) h
  apply withWitness (p := p) (Proof.here (.ex p) (raiseCtx (raiseCtx [ltSentence])))
  exact basePowers ((raiseLevels ((raiseLevels u).more (.ex p))).more p) (Proof.here p _)

end LTF.D.Internal.Exact
