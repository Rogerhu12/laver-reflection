import LTF.D.ActionValue

/-! Introduction and elimination of the guard on the final prefix
digit. The two given readings are identified by uniqueness of digits. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var)
open LTF.D.Internal.Coordinates (actionSub actCongr withWitness)
open LTF.D.Internal.Block (readSub)

variable {n m : Nat} {Γ : Context n} {s M q V i x y z : Term n}

def capped (s M q x z : Term n) : Form n :=
  .ex (.and (actionF s.lift M.lift q.lift x.lift (var 0)) (.neg (.lt z.lift (var 0))))

theorem cappedSub (s M q x z : Term n) (σ : Laver.Arith.Sub n m) :
    (capped s M q x z).sub σ =
    capped (s.sub σ) (M.sub σ) (q.sub σ) (x.sub σ) (z.sub σ) := by
  simp only [capped, Form.ex, Form.and, Form.sub, actionSub, upTerm, Term.sub] <;> rfl

theorem cappedLift (s M q x z : Term n) :
    (capped s M q x z).lift = capped s.lift M.lift q.lift x.lift z.lift := by
  simp only [Form.lift, cappedSub, shiftEq]

theorem capIntro (a : Proof Γ (actionF s M q x y)) (b : Proof Γ (.neg (.lt z y))) :
    Proof Γ (capped s M q x z) := by
  apply Proof.exI y
  simp only [Form.inst, Form.and, Form.sub, actionSub, Term.sub, unplug]
  exact .pair a b

def guardOutput (s M q V i x z : Term n) : Form n :=
  .ex (.and (readF s.lift V.lift i.lift x.lift)
    (.and (readF s.lift V.lift (Laver.Arith.next i.lift) z.lift)
      (.and (actionF s.lift M.lift q.lift x.lift (var 0)) (.neg (.lt z.lift (var 0))))))

def guardTarget (s M q V i x : Term n) : Form n :=
  .ex (guardOutput s.lift M.lift q.lift V.lift i.lift x.lift (var 0))

theorem guardOutputSub (s M q V i x z : Term n) (σ : Laver.Arith.Sub n m) :
    (guardOutput s M q V i x z).sub σ = guardOutput (s.sub σ) (M.sub σ)
      (q.sub σ) (V.sub σ) (i.sub σ) (x.sub σ) (z.sub σ) := by
  simp only [guardOutput, Form.ex, Form.and, Form.sub, readSub, actionSub,
    Laver.Arith.next, Term.sub, upTerm] <;> rfl

theorem guardTargetSub (s M q V i x : Term n) (σ : Laver.Arith.Sub n m) :
    (guardTarget s M q V i x).sub σ = guardTarget (s.sub σ) (M.sub σ)
      (q.sub σ) (V.sub σ) (i.sub σ) (x.sub σ) := by
  simp only [guardTarget, Form.ex, Form.sub, guardOutputSub, Term.sub, upTerm] <;> rfl

theorem guardSub (s M q V i : Term n) (σ : Laver.Arith.Sub n m) :
    (guardF s M q V i).sub σ =
      guardF (s.sub σ) (M.sub σ) (q.sub σ) (V.sub σ) (i.sub σ) := by
  change (Form.ex (guardTarget s.lift M.lift q.lift V.lift i.lift (var 0))).sub σ = _
  simp only [Form.ex, Form.sub, guardTargetSub, Term.sub, upTerm] <;> rfl

theorem putGuard (ri : Proof Γ (readF s V i x))
    (rj : Proof Γ (readF s V (Laver.Arith.next i) z)) (a : Proof Γ (capped s M q x z)) :
    Proof Γ (guardF s M q V i) := by
  change Proof Γ (.ex (guardTarget s.lift M.lift q.lift V.lift i.lift (var 0)))
  apply Proof.exI x
  simp only [Form.inst, guardTargetSub, Term.sub, unplug]
  apply Proof.exI z
  simp only [Form.inst, guardOutputSub, Term.sub, unplug]
  let p := Form.and (actionF s.lift M.lift q.lift x.lift (var 0)) (.neg (.lt z.lift (var 0)))
  apply withWitness (p := p) a
  exact .pair ((shiftRead ri).more p) (.pair ((shiftRead rj).more p) (.here _ _))

theorem readGuardOutput {u v : Term n} (h : Proof Γ (guardOutput s M q V i u v))
    (ri : Proof Γ (readF s V i x)) (rj : Proof Γ (readF s V (Laver.Arith.next i) z)) :
    Proof Γ (capped s M q x z) := by
  let p := Form.and (readF s.lift V.lift i.lift u.lift)
    (.and (readF s.lift V.lift (Laver.Arith.next i.lift) v.lift)
      (.and (actionF s.lift M.lift q.lift u.lift (var 0)) (.neg (.lt v.lift (var 0)))))
  have k := Proof.here p (raiseCtx Γ)
  have l := functionalRead _ _ _ _ _ k.fst ((shiftRead ri).more p)
  have r := functionalRead _ _ _ _ _ k.snd.fst ((shiftRead rj).more p)
  have t := k.snd.snd
  apply withWitness (p := p) h
  exact .pair (actCongr t.fst l (.refl _))
    (.negI (leftLt (r.more _) (.here _ _)) (t.snd.more _))

theorem readGuard (h : Proof Γ (guardF s M q V i)) (ri : Proof Γ (readF s V i x))
    (rj : Proof Γ (readF s V (Laver.Arith.next i) z)) :
    Proof Γ (capped s M q x z) := by
  let p := guardTarget s.lift M.lift q.lift V.lift i.lift (var 0)
  let b := guardOutput s.lift.lift M.lift.lift q.lift.lift V.lift.lift i.lift.lift
    (var 1) (var 0)
  apply Proof.exE (p := p) h
  rw [cappedLift]
  apply Proof.exE (p := b) (Proof.here p (raiseCtx Γ))
  rw [cappedLift]
  exact readGuardOutput (u := var 1) (v := var 0) (Proof.here b _)
    ((shiftRead ((shiftRead ri).more p)).more b) ((shiftRead ((shiftRead rj).more p)).more b)

end LTF.D.Internal.Exact
