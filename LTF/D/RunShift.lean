import LTF.D.EdgeRules
import LTF.D.FromEdges

/-! Partial action on an arithmetic interval of orbit indices.
The last index K is inclusive. An intermediate digit used in a
successor step is always read at an index strictly below K. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num add)
open LTF.D.Internal.Step (composition tailLess)
open LTF.D.Internal.Supply (column tableOK)
open LTF.D.Internal.Block (readSub)
open LTF.D.Internal.Coordinates (reindex actCongr actionSub actionLift readAt shiftColumn)

variable {n m : Nat} {Γ : Context n} {K s M B j q a b c i x y : Term n}

def runInput (K s B j q i x y : Term n) : Form n :=
  .and (.neg (.lt i j)) (.and (.lt (add i q) (Laver.Arith.next K))
    (.and (readF s B i x) (readF s B (add i q) y)))

def shifts (K s M B j q a : Term n) : Form n :=
  .all (.all (.all (.imp (runInput K.lift.lift.lift s.lift.lift.lift B.lift.lift.lift
    j.lift.lift.lift q.lift.lift.lift (var 2) (var 1) (var 0))
    (actionF s.lift.lift.lift M.lift.lift.lift a.lift.lift.lift (var 1) (var 0)))))

theorem runInputSub (K s B j q i x y : Term n) (σ : Laver.Arith.Sub n m) :
    (runInput K s B j q i x y).sub σ =
    runInput (K.sub σ) (s.sub σ) (B.sub σ) (j.sub σ) (q.sub σ)
      (i.sub σ) (x.sub σ) (y.sub σ) := by
  simp only [runInput, Form.and, Form.sub, readSub, Term.sub, Laver.Arith.next]

theorem shiftsSub (K s M B j q a : Term n) (σ : Laver.Arith.Sub n m) :
    (shifts K s M B j q a).sub σ =
    shifts (K.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (j.sub σ) (q.sub σ) (a.sub σ) := by
  simp only [shifts, Form.sub, runInputSub, actionSub, Term.sub, upTerm] <;> rfl

theorem raiseShifts (h : Proof Γ (shifts K s M B j q a)) :
    Proof (raiseCtx Γ) (shifts K.lift s.lift M.lift B.lift j.lift q.lift a.lift) := by
  have k := shiftProof h
  simp only [Form.lift, shiftsSub, shiftEq] at k
  exact k

theorem shiftAt (h : Proof Γ (shifts K s M B j q a))
    (l : Proof Γ (.neg (.lt i j))) (r : Proof Γ (.lt (add i q) (Laver.Arith.next K)))
    (u : Proof Γ (readF s B i x)) (v : Proof Γ (readF s B (add i q) y)) :
    Proof Γ (actionF s M a x y) := by
  unfold shifts at h
  have t := h.spec i
  simp only [Form.inst, Form.sub, runInputSub, actionSub, Term.sub, upTerm, unplug] at t
  change Proof Γ (.all (.all (.imp (runInput K.lift.lift s.lift.lift B.lift.lift
    j.lift.lift q.lift.lift i.lift.lift (var 1) (var 0))
    (actionF s.lift.lift M.lift.lift a.lift.lift (var 1) (var 0))))) at t
  have w := t.spec x
  simp only [Form.inst, Form.sub, runInputSub, actionSub, Term.sub, upTerm, unplug] at w
  change Proof Γ (.all (.imp (runInput K.lift s.lift B.lift j.lift q.lift
    i.lift x.lift (var 0)) (actionF s.lift M.lift a.lift x.lift (var 0)))) at w
  have z := w.spec y
  simp only [Form.inst, Form.sub, runInputSub, actionSub, Term.sub, unplug] at z
  exact z.mp (.pair l (.pair r (.pair u v)))

theorem identityFixes (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M)) :
    Proof Γ (fixesF s M (num 0) s) :=
  fixedBelow levels f (powPos s) (irreflexive s)
    (divIntro (num 0) (sym (.base (.mul0 (two s)))))

theorem runZero (h : Proof Γ (fixesF s M a s))
    (p : Proof Γ (runInput K s B j (num 0) i x y)) :
    Proof Γ (actionF s M a x y) := by
  have r := p.snd.snd.fst
  have t := reindex p.snd.snd.snd (.base (.add0 i))
  have e := functionalRead _ _ _ _ _ r t
  rw [digitSplit] at r
  exact actCongr (fixedRead h r.fst) (.refl x) e

theorem zeroShifts (h : Proof Γ (fixesF s M a s)) (K B j : Term n) :
    Proof Γ (shifts K s M B j (num 0) a) := by
  let p := runInput K.lift.lift.lift s.lift.lift.lift B.lift.lift.lift j.lift.lift.lift
    (num 0) (var 2) (var 1) (var 0)
  have k := raiseFixes (raiseFixes (raiseFixes h))
  exact .gen (.gen (.gen (.intro (runZero (k.more p) (.here p _)))))

structure RunStep (Γ : Context n) (K s M B j q a b c : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  col : Proof Γ (column K s B)
  ha : Proof Γ (.lt a (two s))
  hb : Proof Γ (.lt b (two s))
  comp : Proof Γ (composition (two s) M a b c)
  step : Proof Γ (shifts K s M B j (num 1) a)
  prev : Proof Γ (shifts K s M B j q b)

theorem RunStep.up (d : RunStep Γ K s M B j q a b c) :
    RunStep (raiseCtx Γ) K.lift s.lift M.lift B.lift j.lift q.lift a.lift b.lift c.lift :=
  ⟨raiseLevels d.levels, Path.raiseOK d.table, shiftColumn d.col, shiftLess d.ha,
    shiftLess d.hb, raiseComposition d.comp, raiseShifts d.step, raiseShifts d.prev⟩

theorem RunStep.more (d : RunStep Γ K s M B j q a b c) (p : Form n) :
    RunStep (p :: Γ) K s M B j q a b c :=
  ⟨d.levels.more p, d.table.more p, d.col.more p, d.ha.more p, d.hb.more p,
    d.comp.more p, d.step.more p, d.prev.more p⟩

theorem RunStep.atDigit {z : Term n} (d : RunStep Γ K s M B j q a b c)
    (h : Proof Γ (runInput K s B j (Laver.Arith.next q) i x y))
    (r : Proof Γ (readF s B (add i q) z)) : Proof Γ (actionF s M c x y) := by
  have e : Proof Γ (.eq (add i (Laver.Arith.next q)) (Laver.Arith.next (add i q))) :=
    .base (.addS i q)
  have lt := leftLt (sym e) h.snd.fst
  have mid := (cancelSuccLt (add i q) K).closed.mp lt
  have low : Proof Γ (.neg (.lt (add i q) j)) :=
    .negI (tailLess (leftLt (addSwap q i) (.here _ _))) (h.fst.more _)
  have l := shiftAt d.prev h.fst (ltTrans mid (selfNext K)) h.snd.snd.fst r
  have k := shiftAt d.step low lt r (reindex h.snd.snd.snd e)
  exact composeAction d.levels d.table d.ha d.hb d.comp l k

theorem RunStep.move (d : RunStep Γ K s M B j q a b c)
    (h : Proof Γ (runInput K s B j (Laver.Arith.next q) i x y)) :
    Proof Γ (actionF s M c x y) := by
  have mid := (cancelSuccLt (add i q) K).closed.mp
    (leftLt (sym (.base (.addS i q))) h.snd.fst)
  let p := readF s.lift B.lift (add i.lift q.lift) (var 0)
  apply Proof.exE (p := p) (readAt d.col mid)
  rw [actionLift]
  have k := shiftProof h
  simp only [Form.lift, runInputSub, Laver.Arith.next, Term.sub, shiftEq] at k
  exact (d.up.more p).atDigit (k.more p) (Proof.here p _)

theorem RunStep.result (d : RunStep Γ K s M B j q a b c) :
    Proof Γ (shifts K s M B j (Laver.Arith.next q) c) := by
  let p := runInput K.lift.lift.lift s.lift.lift.lift B.lift.lift.lift j.lift.lift.lift
    (Laver.Arith.next q.lift.lift.lift) (var 2) (var 1) (var 0)
  exact .gen (.gen (.gen (.intro ((d.up.up.up.more p).move (.here p _)))))

end LTF.D.Internal.Exact
