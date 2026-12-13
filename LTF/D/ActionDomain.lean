import LTF.D.ActionValue
import LTF.D.FixedBelow

/-! Restriction of realized action values and transport of an entire
fixed interval. Neither argument assigns a value to a saturated cell. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num add)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C raiseEntry)
open LTF.D.Internal.Projection (powerLt)
variable {n : Nat} {Γ : Context n} {s M a b r x y i z u : Term n}

theorem outputLt (h : Proof Γ (actionF s M a x y)) : Proof Γ (.lt y s) := by
  let p := Form.and (C (two s.lift) M.lift a.lift (two x.lift) (var 0))
    (valueF s.lift y.lift (var 0))
  apply Proof.exE (p := p) h.snd
  simp only [Form.lift, Form.sub, shiftEq]
  exact (Proof.here p _).snd.fst

theorem fixedRead (h : Proof Γ (fixesF s M a x)) (e : Proof Γ (.lt i x)) :
    Proof Γ (actionF s M a i i) := by
  have k := specializeBelow h e
  simp only [Form.inst, fixBody, Coordinates.actionSub, Term.sub, unplug] at k
  exact k

theorem fixedFactorPositive (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (h : Proof Γ (fixesF s M a x))
    (b : Proof Γ (.lt (num 0) x)) : Proof Γ (dividesF (two x) a) := by
  let c := Form.eq x.lift (add (num 0) (Laver.Arith.next (var 0)))
  apply Proof.exE (p := c) ((Proof.base (.ldef (num 0) x)).fst.mp b)
  rw [divLift]
  have e := tr (Proof.here c (raiseCtx Γ)) (zeroPlus (Laver.Arith.next (var 0)))
  have k := (h.fresh.more c).mp (rightLt (selfNext _) (sym e))
  have d := fixedDivisor ((raiseLevels levels).more c) ((Path.raiseOK f).more c)
    ((shiftLess ha).more c) k
  exact lowerPower d (.negI (rightLt (.here _ _) (e.more _)) (noSelf _))

theorem fixedFactor (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (h : Proof Γ (fixesF s M a x)) :
    Proof Γ (dividesF (two x) a) := by
  let t := Form.lt (num 0) x
  apply Step.byCases t (.neg t) _ (.intro (.here _ _))
  · exact .intro (fixedFactorPositive (levels.more _) (f.more _) (ha.more _)
      (h.more _) (.here _ _))
  · exact .intro (lowerPower (unitDivisor a) (.here _ _))

theorem moveDivisor (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (c : Proof Γ (C (two s) M a b r)) (h : Proof Γ (actionF s M a x y))
    (d : Proof Γ (dividesF (two x) b)) : Proof Γ (dividesF (two y) r) := by
  let p := Form.and (C (two s.lift) M.lift a.lift (two x.lift) (var 0))
    (valueF s.lift y.lift (var 0))
  apply Proof.exE (p := p) h.snd
  rw [divLift]
  have k := Proof.here p (raiseCtx Γ)
  have t := (shiftLess h.fst).more p
  have q : Inputs (p :: raiseCtx Γ) s.lift M.lift a.lift x.lift (two x.lift)
      b.lift (var 0) r.lift :=
    ⟨(shiftLess ha).more p, powerLt t, (shiftLess hb).more p, powerValue t,
      (Step.raiseDvd d).more p, k.fst, (raiseEntry c).more p⟩
  exact carry ((raiseLevels levels).more p) ((Path.raiseOK f).more p) q
    k.snd.fst k.snd.snd.fst

theorem fixLift (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hb : Proof Γ (.lt b (two s)))
    (hr : Proof Γ (.lt r (two s))) (c : Proof Γ (C (two s) M a b r))
    (h : Proof Γ (actionF s M a x y)) (k : Proof Γ (fixesF s M b x)) :
    Proof Γ (fixesF s M r y) :=
  fixedBelow levels f hr (noReverse (outputLt h))
    (moveDivisor levels f ha hb c h (fixedFactor levels f hb k))

theorem lowerNonzero (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (h : Proof Γ (actionF s M a x y))
    (b : Proof Γ (.lt i x)) (c : Proof Γ (C (two s) M a (two i) z)) :
    Proof Γ (.neg (.eq z (num 0))) := by
  let p := Form.and (C (two s.lift) M.lift a.lift (two x.lift) (var 0))
    (valueF s.lift y.lift (var 0))
  apply Proof.exE (p := p) h.snd
  simp only [Form.lift, Form.sub, shiftEq]
  have k := Proof.here p (raiseCtx Γ)
  have t := (shiftLess (ltTrans b h.fst)).more p
  have q : Inputs (p :: raiseCtx Γ) s.lift M.lift a.lift i.lift (two i.lift)
      (two x.lift) z.lift (var 0) :=
    ⟨(shiftLess ha).more p, powerLt t, (shiftLess (powerLt h.fst)).more p, powerValue t,
      Projection.powerDvd ((shiftLess b).more p), (raiseEntry c).more p, k.fst⟩
  let e := Form.eq z.lift (num 0)
  have d : Proof (e :: p :: raiseCtx Γ) (dividesF (two (Laver.Arith.next y.lift)) z.lift) :=
    divIntro (num 0) (tr (Proof.here e _) (sym (.base (.mul0 _))))
  have w := carryPower (((raiseLevels levels).more p).more e)
    (((Path.raiseOK f).more p).more e) (q.more e) (k.snd.fst.more e) d
  exact .negI w (k.snd.snd.snd.more e)

def realized (s M a i : Term n) :=
  Form.ex (actionF s.lift M.lift a.lift i.lift (var 0))

theorem realizedLift (s M a i : Term n) :
    (realized s M a i).lift = realized s.lift M.lift a.lift i.lift := by
  simp only [realized, Form.ex, Form.lift, Form.sub, Coordinates.actionSub,
    Term.sub, upTerm, shiftEq] <;> rfl

theorem fromValue (h : Proof Γ (.lt i s)) (c : Proof Γ (C (two s) M a (two i) z))
    (hz : Proof Γ (.lt z (two s))) (ne : Proof Γ (.neg (.eq z (num 0)))) :
    Proof Γ (realized s M a i) := by
  let v := valueF s.lift (var 0) z.lift
  apply Coordinates.withWitness (p := v) (((valueExists s z).closed.mp hz).mp ne)
  refine .pair ((shiftLess h).more v) (.exI z.lift ?_)
  change Proof _ ((Form.and (C (two s.lift.lift) M.lift.lift a.lift.lift
    (two i.lift.lift) (var 0)) (valueF s.lift.lift (var 1) (var 0))).inst z.lift)
  simp only [Form.inst, Form.and, Form.sub, Step.entrySub, Projection.valueSub,
    two, Term.sub, unplug]
  exact .pair ((raiseEntry c).more v) (Proof.here v _)

theorem realizedBelow (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (h : Proof Γ (actionF s M a x y))
    (b : Proof Γ (.lt i x)) : Proof Γ (realized s M a i) := by
  let p := Step.datum (two s.lift) M.lift a.lift (two i.lift) (var 0)
  have t := ltTrans b h.fst
  apply Proof.exE (p := p) (Step.findEntry f.snd.snd.snd f.snd.fst ha (powerLt t))
  rw [realizedLift]
  have k := Proof.here p (raiseCtx Γ)
  have e := lowerNonzero ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftLess ha).more p) ((raiseAction h).more p) ((shiftLess b).more p) k.snd.fst
  exact fromValue ((shiftLess t).more p) k.snd.fst k.fst e

end LTF.D.Internal.Exact
