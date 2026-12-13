import LTF.D.Rise

namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var)
variable {n : Nat} {Γ : Context n} {d M a b x u v : Term n}

theorem riseFromPair (h : Proof Γ (ready d M a)) (hb : Proof Γ (.lt b d))
    (cx : Proof Γ (datum d M a b x)) (cu : Proof Γ (datum d M a (num 1) u))
    (cv : Proof Γ (C d M b (num 1) v)) : Proof Γ (found d M a v) := by
  have f := (dynamicStep d M a b x u v).closed.mp h.fst
  have g := (f.mp (.pair h.snd.snd.fst (.pair hb h.snd.fst))).mp
    (.pair cv (.pair cx.snd.fst cu.snd.fst))
  let p := Form.and (.lt (var 0) d.lift)
    (.and (C d.lift M.lift a.lift v.lift (var 0)) (C d.lift M.lift x.lift u.lift (var 0)))
  apply Proof.exE (p := p) g
  have w := Proof.here p (raiseCtx Γ)
  have r := climb ((readyLift h).more p) ((datumLift cx).more p) ((datumLift cu).more p) w.snd.snd
  rw [foundLift]
  exact recordEntry (x := var 0) (.pair w.fst (.pair w.snd.fst r))

theorem riseFromEntry (h : Proof Γ (ready d M a)) (hb : Proof Γ (.lt b d))
    (cx : Proof Γ (datum d M a b x)) (cv : Proof Γ (C d M b (num 1) v)) :
    Proof Γ (found d M a v) := by
  let p := datum d.lift M.lift a.lift (num 1) (var 0)
  apply Proof.exE (p := p) (firstGrowth h.fst h.snd.fst h.snd.snd.fst)
  rw [foundLift]
  exact riseFromPair ((readyLift h).more p) ((shiftLess hb).more p)
    ((datumLift cx).more p) (.here p _) ((raiseEntry cv).more p)

theorem riseNext (h : Proof Γ (ready d M a)) (hb : Proof Γ (.lt b d))
    (prev : Proof Γ (found d M a b)) (cv : Proof Γ (C d M b (num 1) v)) :
    Proof Γ (found d M a v) := by
  let p := datum d.lift M.lift a.lift b.lift (var 0)
  apply Proof.exE (p := p) prev
  rw [foundLift]
  exact riseFromEntry ((readyLift h).more p) ((shiftLess hb).more p) (.here p _)
    ((raiseEntry cv).more p)

theorem growAdvance (h : Proof Γ (ready d M a)) :
    Proof (raiseCtx Γ) (boundedStep d (found d.lift M.lift a.lift (var 0))) := by
  let p := found d.lift M.lift a.lift (var 0)
  let b := Form.lt (Laver.Arith.next (var 0)) d.lift
  have k := (Proof.here b (raiseCtx Γ)).more p
  have hb := ltTrans (selfNext (var 0)) k
  have f := ((readyLift h).more b).more p
  have e := (firstAt d.lift M.lift (var 0) f.fst hb).fst.mp k
  apply Proof.intro
  apply Proof.intro
  simp only [foundSub, Term.sub, skeep]
  exact riseNext f hb (.here p _) e

theorem growWrap (h : Proof Γ (ready d M a)) :
    Proof (raiseCtx Γ) (boundedWrap d (found d.lift M.lift a.lift (var 0))) := by
  let p := found d.lift M.lift a.lift (var 0)
  let eq := Form.eq (Laver.Arith.next (var 0)) d.lift
  have k := (Proof.here eq (raiseCtx Γ)).more p
  have hb := rightLt (selfNext (var 0)) k
  have f := ((readyLift h).more eq).more p
  have e := (firstAt d.lift M.lift (var 0) f.fst hb).snd.mp k
  apply Proof.intro
  apply Proof.intro
  simp only [Form.inst, foundSub, Term.sub, unplug, foundLift]
  exact riseNext f hb (.here p _) e

theorem growRow (h : Proof Γ (ready d M a)) : Proof Γ (goodRow d M a) := by
  refine cyclicBelow d _ h.snd.fst ?_ (growAdvance h) (growWrap h)
  simp only [Form.inst, foundSub, Term.sub, unplug]
  exact firstGrowth h.fst h.snd.fst h.snd.snd.fst

def riseTable (d M : Term n) := below d (goodRow d.lift M.lift (var 0))

theorem allRows (h : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d)) :
    Proof Γ (riseTable d M) := by
  apply downward d (goodRow d.lift M.lift (var 0))
  have e : insertAfter (goodRow d.lift M.lift (var 0)) =
      goodRow d.lift.lift M.lift.lift (var 0) := by
    simp only [insertAfter, goodRowSub, Term.sub, upTerm, shiftEq] <;> rfl
  unfold descentStep
  rw [e]
  let b := Form.lt (var 0) d.lift
  let q := higher d.lift M.lift (var 0)
  exact .intro (.intro (growRow (.pair (((validLift h).more b).more q)
    (.pair (((shiftLess hd).more b).more q)
      (.pair ((Proof.here b _).more q) (.here q _))))))

theorem tableRise (h : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d))
    (ha : Proof Γ (.lt a d)) (hb : Proof Γ (.lt b d)) (c : Proof Γ (C d M a b x)) :
    Proof Γ (grows a x) := by
  have k := specializeBelow (allRows h hd) ha
  simp only [Form.inst, goodRowSub, Term.sub, unplug] at k
  exact readGrowth (rowAt k hb) c

def riseSentence : Form 0 :=
  close (Form.imp (valid (var 1) (var 0)) (.imp (.lt (num 1) (var 1))
    (riseTable (var 1) (var 0))) : Form 2)

theorem riseProof : PA riseSentence :=
  closeProof (n := 2) (.intro (.intro (allRows
    ((Proof.here (valid (var 1) (var 0)) []).more (.lt (num 1) (var 1))) (.here _ _))))

end LTF.D.Internal.Step
