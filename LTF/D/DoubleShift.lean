import LTF.D.PrefixShift

/-! Two translations of the same positive size. The source of
the second translation is strictly below K, even if the final
target is K. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var add)
open LTF.D.Internal.Step (tailLess)
open LTF.D.Internal.Coordinates (actionLift reindex readAt)

variable {n : Nat} {Γ : Context n} {K s M B a b c i j q t x y z : Term n}

structure DoubleStep (Γ : Context n) (K s M B a b c i q t : Term n) : Prop where
  rows : Precompose Γ K s M B a b c
  left : Proof Γ (shifts K s M B i q a)
  right : Proof Γ (shifts K s M B (Laver.Arith.next i) q b)
  pos : Proof Γ (.lt (num 0) q)
  size : Proof Γ (.eq t (add q q))

theorem DoubleStep.up (d : DoubleStep Γ K s M B a b c i q t) :
    DoubleStep (raiseCtx Γ) K.lift s.lift M.lift B.lift a.lift b.lift c.lift
      i.lift q.lift t.lift :=
  ⟨d.rows.up, raiseShifts d.left, raiseShifts d.right, shiftLess d.pos, shiftEqual d.size⟩

theorem DoubleStep.more (d : DoubleStep Γ K s M B a b c i q t) (p : Form n) :
    DoubleStep (p :: Γ) K s M B a b c i q t :=
  ⟨d.rows.more p, d.left.more p, d.right.more p, d.pos.more p, d.size.more p⟩

theorem DoubleStep.endIndex (d : DoubleStep Γ K s M B a b c i q t) (j : Term n) :
    Proof Γ (.eq (add j t) (add (add j q) q)) :=
  tr (addL j d.size) (sym (assoc j q q))

theorem DoubleStep.mid (d : DoubleStep Γ K s M B a b c i q t)
    (v : Proof Γ (.lt (add j t) (Laver.Arith.next K))) : Proof Γ (.lt (add j q) K) := by
  have w := leftLt (sym (d.endIndex j)) v
  have r : Proof Γ (.neg (.lt K (add (add j q) q))) := .negI (w.more _) (noReverseSucc (.here _ _))
  exact ltOfNotGt (Block.afterAdd (add j q) d.pos) r

theorem DoubleStep.atMid (d : DoubleStep Γ K s M B a b c i q t)
    (h : Proof Γ (runInput K s B (Laver.Arith.next i) t j x y))
    (v : Proof Γ (readF s B (add j q) z)) : Proof Γ (actionF s M c x y) := by
  have e := d.endIndex j
  have l : Proof Γ (.neg (.lt (add j q) i)) :=
    .negI (ltTrans (tailLess (leftLt (addSwap q j) (.here _ _))) (selfNext i)) (h.fst.more _)
  have k := shiftAt d.right h.fst (ltTrans (d.mid h.snd.fst) (selfNext K)) h.snd.snd.fst v
  have m := shiftAt d.left l (leftLt (sym e) h.snd.fst) v (reindex h.snd.snd.snd e)
  exact composeAction d.rows.levels d.rows.table d.rows.ha d.rows.hb d.rows.comp k m

theorem DoubleStep.move (d : DoubleStep Γ K s M B a b c i q t)
    (h : Proof Γ (runInput K s B (Laver.Arith.next i) t j x y)) :
    Proof Γ (actionF s M c x y) := by
  let p := readF s.lift B.lift (add j.lift q.lift) (var 0)
  apply Proof.exE (p := p) (readAt d.rows.col (d.mid h.snd.fst))
  rw [actionLift]
  have k := shiftProof h
  simp only [Form.lift, runInputSub, Laver.Arith.next, Term.sub, shiftEq] at k
  exact (d.up.more p).atMid (k.more p) (Proof.here p _)

theorem DoubleStep.result (d : DoubleStep Γ K s M B a b c i q t) :
    Proof Γ (shifts K s M B (Laver.Arith.next i) t c) := by
  let p := runInput K.lift.lift.lift s.lift.lift.lift B.lift.lift.lift
    (Laver.Arith.next i.lift.lift.lift) t.lift.lift.lift (var 2) (var 1) (var 0)
  exact .gen (.gen (.gen (.intro ((d.up.up.up.more p).move (.here p _)))))

end LTF.D.Internal.Exact
