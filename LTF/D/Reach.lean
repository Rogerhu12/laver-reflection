import LTF.D.OrbitExtend

/-! Extension is applied at the previous level, so one table covers
all steps and the last reading is still strictly below its level. -/
namespace LTF.D.Internal.Path

open Laver.Arith
open Laver.Arith.Term (num var pow)
open LTF.D.Internal.Block
open LTF.D.Internal.Supply (tableOK)
variable {n : Nat} {Γ : Context n} {k d s M : Term n}

theorem noHops (p : Form (n+1)) : Proof Γ (below (num 0) p) := by
  apply Proof.gen
  apply Proof.intro
  exact .reductio ((Proof.here _ _).more _) (notLtZero (var 0))

theorem zeroRead (hd : Proof Γ (.lt (num 0) d)) :
    Proof Γ (readF d (num 0) (num 0) (num 0)) := by
  have v := readAppended hd (posPow hd (num 0)) hd
  exact moveCode v (tr (addL (num 0) (.base (.mul0 (pow d (num 0))))) (.base (.add0 _)))

theorem start (h : Proof Γ (tableOK s M)) : Proof Γ (stage (num 0) s M) := by
  let b := Form.neg (.lt (var 0) s.lift)
  have hs := (shiftLess h.fst).more b
  have hd := ltOfNotGt hs (Proof.here b (raiseCtx Γ))
  have z := zeroRead hd
  exact .pair h (.gen (.intro (putPath (B := num 0) (x := num 0)
    (.pair (posPow hd _) (.pair (.pair z (noHops _)) (.pair z hs))))))

def available (s : Term n) : Form n :=
  .ex (.ex (covers s.lift.lift (var 1) (var 0)))

def rich (n : Nat) : Form n := .all (available (var 0))

theorem atLevel (h : Proof Γ (rich n)) (s : Term n) : Proof Γ (available s) := by
  have k := h.spec s
  simp only [available, Form.inst, Form.ex, Form.sub, coversSub, Term.sub, upTerm] at k
  exact k

theorem raiseRich (h : Proof Γ (rich n)) : Proof (raiseCtx Γ) (rich (n+1)) := by
  have k := shiftProof h
  simp only [rich, available, Form.lift, Form.ex, Form.sub, coversSub, Term.sub, upTerm] at k
  exact k

theorem reachLift (k : Term n) : (reachable k).lift = reachable k.lift := by
  simp only [Form.lift, reachableSub, shiftEq]

theorem emptyPath (h : Proof Γ (rich n)) : Proof Γ (reachable (num 0)) := by
  let p : Form (n+1) := .ex (covers (num 0) (var 1) (var 0))
  let q : Form (n+2) := covers (num 0) (var 1) (var 0)
  apply Proof.exE (p := p) (atLevel h (num 0))
  rw [reachLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [reachLift]
  exact putReachable (start (s := var 1) (M := var 0) (Proof.here q _).fst)

theorem reachFromStage (h : Proof Γ (rich n)) (r : Proof Γ (stage k s M)) :
    Proof Γ (reachable (Laver.Arith.next k)) := by
  let p : Form (n+1) := .ex (covers s.lift.lift (var 1) (var 0))
  let q := covers s.lift.lift (var 1) (var 0)
  apply Proof.exE (p := p) (atLevel h s)
  rw [reachLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [reachLift]
  exact putReachable (prolong (S := var 1) (N := var 0) (.here q _)
    ((shiftStage ((shiftStage r).more p)).more q))

theorem reachSucc (h : Proof Γ (rich n)) (r : Proof Γ (reachable k)) :
    Proof Γ (reachable (Laver.Arith.next k)) := by
  let p := level k.lift (var 0)
  let q := stage k.lift.lift (var 1) (var 0)
  apply Proof.exE (p := p) r
  rw [reachLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [reachLift]
  exact reachFromStage (s := var 1) (M := var 0)
    ((raiseRich ((raiseRich h).more p)).more q) (.here q _)

theorem induct (h : Proof Γ (rich n)) : Proof Γ (.all (reachable (var 0))) := by
  let p : Form (n+1) := reachable (var 0)
  refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
  · simp only [p, Form.inst, reachableSub, Term.sub]
    exact emptyPath h
  · simp only [p, reachableSub, Term.sub]
    exact reachSucc (k := var 0) ((raiseRich h).more p) (.here p _)

def sentence : Form 0 := .imp ltSentence (.all (reachable (var 0)))

theorem proof : PA sentence := by
  have h : Proof [ltSentence] (rich 0) := (ltSegment.more ltSentence).mp (.here _ _)
  exact .intro (induct h)

end LTF.D.Internal.Path
