import LTF.D.SyncStep

/-! Internal iteration of the double step. The penultimate column is
kept, so that both the edge and the equation with the fixed row can
be transported at every induction step. -/
namespace LTF.D.Internal.Exact.Sync

open Laver.Arith
open Laver.Arith.Term (num var add mul)
open LTF.D.Internal.Supply (edge column tableOK radix)
open LTF.D.Internal.Coordinates (transport transportAt shiftColumn readAt withWitness reindex)
open LTF.D.Internal.Block (readSub readLift)
open LTF.D.Internal.Step (C composition)

variable {n m : Nat} {Γ : Context n}
variable {H K s M B a b c i j x y z U V W T L R P k D A X Y Z len : Term n}

def pos (A D i : Term n) := add A (mul (add D D) i)

theorem posZero (A D : Term n) : Proof Γ (.eq (pos A D (num 0)) A) :=
  tr (addL A (.base (.mul0 _))) (.base (.add0 A))

theorem posNext (A D i : Term n) :
    Proof Γ (.eq (pos A D (Laver.Arith.next i)) (add (add (pos A D i) D) D)) :=
  tr (addL A (.base (.mulS (add D D) i)))
    (tr (sym (assoc A (mul (add D D) i) (add D D))) (sym (assoc (pos A D i) D D)))

def state (H s M B a P T i len W U : Term n) : Form n :=
  .and (paired H s M B a W U i) (.and (edge H s M B U) (PathPack.ends len H s M B P T U))

def ending (H s M B a P T i len W : Term n) : Form n :=
  .ex (state H.lift s.lift M.lift B.lift a.lift P.lift T.lift i.lift len.lift W.lift (var 0))

def run (H s M B a P T i len : Term n) : Form n :=
  .ex (ending H.lift s.lift M.lift B.lift a.lift P.lift T.lift i.lift len.lift (var 0))

theorem stateSub (H s M B a P T i len W U : Term n) (σ : Laver.Arith.Sub n m) :
    (state H s M B a P T i len W U).sub σ =
      state (H.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (a.sub σ) (P.sub σ) (T.sub σ) (i.sub σ) (len.sub σ) (W.sub σ) (U.sub σ) := by
  simp only [state, Form.and, Form.sub, pairedSub, Coordinates.edgeSub, PathPack.endsSub]

theorem endingSub (H s M B a P T i len W : Term n) (σ : Laver.Arith.Sub n m) :
    (ending H s M B a P T i len W).sub σ =
      ending (H.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (a.sub σ) (P.sub σ) (T.sub σ) (i.sub σ) (len.sub σ) (W.sub σ) := by
  simp only [ending, Form.ex, Form.sub, stateSub, upTerm, Term.sub] <;> rfl

theorem runSub (H s M B a P T i len : Term n) (σ : Laver.Arith.Sub n m) :
    (run H s M B a P T i len).sub σ =
      run (H.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (a.sub σ) (P.sub σ) (T.sub σ) (i.sub σ) (len.sub σ) := by
  simp only [run, Form.ex, Form.sub, endingSub, upTerm, Term.sub] <;> rfl

theorem raiseState (h : Proof Γ (state H s M B a P T i len W U)) :
    Proof (raiseCtx Γ) (state H.lift s.lift M.lift B.lift a.lift P.lift T.lift i.lift
      len.lift W.lift U.lift) := by
  have g := shiftProof h
  simp only [Form.lift, stateSub, shiftEq] at g
  exact g

theorem save (h : Proof Γ (state H s M B a P T i len W U)) :
    Proof Γ (run H s M B a P T i len) := by
  apply Proof.exI W
  simp only [Form.inst, endingSub, Term.sub, unplug]
  apply Proof.exI U
  simp only [Form.inst, stateSub, Term.sub, unplug]
  exact h

theorem changeIndex (h : Proof Γ (run H s M B a P T i len)) (e : Proof Γ (.eq i j)) :
    Proof Γ (run H s M B a P T j len) := by
  have k := Proof.replace (run H.lift s.lift M.lift B.lift a.lift P.lift T.lift
    (var 0) len.lift) e
  simp only [Form.inst, runSub, Term.sub, unplug] at k
  exact k h

theorem Course.record (d : Course Γ H K s M B a b P D)
    (h : Proof Γ (state H s M B a P T i len W U))
    (l : Proof Γ (paired H s M B a U V (add i D)))
    (r : Proof Γ (paired H s M B a V X (add (add i D) D))) :
    Proof Γ (run H s M B a P T (add (add i D) D) (Laver.Arith.next len)) := by
  have f := d.drv.table
  have g := d.drv.levels
  have u := h.fst.fst.snd.fst
  have v := l.fst.snd.fst
  have w := r.fst.snd.fst
  have e := chainEdge g f u v w l.snd r.snd
  have k := chainEdge g f d.base u w h.snd.fst e
  have t := d.drv.twoStep h.fst.fst.snd.snd.fst l.fst.snd.snd.fst r.fst.snd.snd.fst
  have path := PathPack.step f.fst h.snd.snd r.fst.fst w k (.pair e t)
  exact save (W := V) (U := X) (.pair r (.pair k path))

theorem Course.extend (d : Course Γ H K s M B a b P D)
    (h : Proof Γ (state H s M B a P T i len W U))
    (g : Proof Γ (.lt (add (add i D) D) K)) :
    Proof Γ (run H s M B a P T (add (add i D) D) (Laver.Arith.next len)) := by
  let p := paired H.lift s.lift M.lift B.lift a.lift U.lift (var 0) (add i.lift D.lift)
  let q := paired H.lift.lift s.lift.lift M.lift.lift B.lift.lift a.lift.lift (var 1) (var 0)
    (add (add i.lift.lift D.lift.lift) D.lift.lift)
  apply Proof.exE (p := p) (d.go h.fst (headLess g))
  simp only [Form.lift, runSub, Term.sub, Laver.Arith.next, shiftEq]
  have v := Proof.here p (raiseCtx Γ)
  apply Proof.exE (p := q) ((d.under p).go v ((shiftLess g).more p))
  simp only [Form.lift, runSub, Term.sub, Laver.Arith.next, shiftEq]
  exact ((d.under p).under q).record (V := var 1) (X := var 0)
    ((raiseState ((raiseState h).more p)).more q) ((raisePaired v).more q) (Proof.here q _)

theorem Course.continueRun (d : Course Γ H K s M B a b P D)
    (h : Proof Γ (run H s M B a P T i len))
    (g : Proof Γ (.lt (add (add i D) D) K)) :
    Proof Γ (run H s M B a P T (add (add i D) D) (Laver.Arith.next len)) := by
  let p := ending H.lift s.lift M.lift B.lift a.lift P.lift T.lift i.lift len.lift (var 0)
  let q := state H.lift.lift s.lift.lift M.lift.lift B.lift.lift a.lift.lift P.lift.lift
    T.lift.lift i.lift.lift len.lift.lift (var 1) (var 0)
  apply Proof.exE (p := p) h
  simp only [Form.lift, runSub, Term.sub, Laver.Arith.next, shiftEq]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  simp only [Form.lift, runSub, Term.sub, Laver.Arith.next, shiftEq]
  exact ((d.under p).under q).extend (W := var 1) (U := var 0) (Proof.here q _)
    ((shiftLess ((shiftLess g).more p)).more q)

theorem Course.runTo (d : Course Γ H K s M B a b P D)
    (h : Proof Γ (paired H s M B a W T A)) (e : Proof Γ (edge H s M B T))
    (g : Proof Γ (.lt (pos A D len) K)) :
    Proof Γ (run H s M B a P T (pos A D len) len) := by
  let p : Form (n+1) := .imp (.lt (pos A.lift D.lift (var 0)) K.lift)
    (run H.lift s.lift M.lift B.lift a.lift P.lift T.lift (pos A.lift D.lift (var 0)) (var 0))
  have seed := PathPack.seed d.drv.table.fst h.fst.fst h.fst.snd.fst e P
  have start : Proof Γ (run H s M B a P T A (num 0)) :=
    save (W := W) (U := T) (.pair h (.pair e seed))
  have all : Proof Γ (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, runSub, pos, Term.sub, unplug]
      exact .intro ((changeIndex start (sym (posZero A D))).more _)
    · let r := Form.lt (pos A.lift D.lift (Laver.Arith.next (var 0))) K.lift
      have t := Proof.here r (p :: raiseCtx Γ)
      have eq := posNext (Γ := r :: p :: raiseCtx Γ) A.lift D.lift (var 0)
      have bound := leftLt (sym eq) t
      have current := ((Proof.here p (raiseCtx Γ)).more r).mp (headLess (headLess bound))
      have v := ((d.up.more p).more r).continueRun current bound
      simp only [p, Form.sub, runSub, pos, Term.sub, skeep]
      exact .intro (changeIndex v (sym eq))
  have u := all.spec len
  simp only [p, Form.inst, Form.sub, runSub, pos, Term.sub, unplug] at u
  exact u.mp g

def completed (H s M B P T len : Term n) : Form n :=
  .ex (PathPack.ends len.lift H.lift s.lift M.lift B.lift P.lift T.lift (var 0))

theorem completedSub (H s M B P T len : Term n) (σ : Laver.Arith.Sub n m) :
    (completed H s M B P T len).sub σ =
      completed (H.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (P.sub σ) (T.sub σ) (len.sub σ) := by
  simp only [completed, Form.ex, Form.sub, PathPack.endsSub, upTerm, Term.sub] <;> rfl

theorem finishRun (u : Proof Γ (run H s M B a P T i len)) :
    Proof Γ (completed H s M B P T len) := by
  let p := ending H.lift s.lift M.lift B.lift a.lift P.lift T.lift i.lift len.lift (var 0)
  apply Proof.exE (p := p) u
  simp only [Form.lift, completedSub, shiftEq]
  apply withWitness (p := state H.lift.lift s.lift.lift M.lift.lift B.lift.lift a.lift.lift
    P.lift.lift T.lift.lift i.lift.lift len.lift.lift (var 1) (var 0)) (Proof.here p (raiseCtx Γ))
  exact .snd (.snd (.here _ _))

end LTF.D.Internal.Exact.Sync
