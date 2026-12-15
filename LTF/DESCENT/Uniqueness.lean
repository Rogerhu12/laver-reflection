import LTF.DESCENT.Slice

/-! Decode uniqueness, including the extra temporary and shadowing
of variable 1 in the inner universal. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.DESCENT.Code
open LTF.LA2.Checker (WF)
open LTF.B.Raw.ZACode (scheme sepA replA)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X) {p n z q : M}

def premise (n p : M) := each (num 0) (arrow (member (num 0) (input n)) (uniqueOutput n p))

theorem oldValue (h : WF p) (b : Span.Bound p n) (e : M) (a x y : X) :
    w.holds p (w.put (w.put (w.put e (input n) a) (num 0) x) (num 1) y) ↔
    w.binary p e x y :=
  ((((Same.refl w p e).high h b (inputBound n) a).both _ x).both _ y).truth h

theorem candidate (h : WF p) (b : Span.Bound p n) (e : M) (a x y t v : X) :
    w.holds p
      (w.put (w.put (w.put (w.put (w.put e (input n) a) (num 0) x)
        (num 1) y) (auxiliary n) t) (num 1) v) ↔ w.binary p e x v := by
  let σ := w.put (w.put e (input n) a) (num 0) x
  have old := (Same.refl w p (w.put σ (num 1) y)).high h b (auxiliaryBound n) t
  exact ((old.both (num 1) v).truth h).trans
    ((w.overwrite h σ (num 1) y v).trans (w.oldValue h b e a x v))

theorem uniquenessAt (h : WF p) (b : Span.Bound p n) (e : M) (a x : X) :
    w.holds (uniqueOutput n p) (w.put (w.put e (input n) a) (num 0) x) ↔
    ∃ y, w.binary p e x y ∧ ∀ v, w.binary p e x v → v = y := by
  simp only [uniqueOutput,w.someAt,w.conjAt,w.eqAt,w.allAt,w.impAt,
    w.oldValue h b,w.candidate h b,w.other _ _ (auxOne n),w.other _ _ (Ne.symm (auxOne n)),
    w.here,exists_eq_left]

theorem premiseAt (h : WF p) (b : Span.Bound p n) (e : M) (a : X) :
    w.holds (premise n p) (w.put e (input n) a) ↔
      G.FunctionalOn w.mem (w.binary p e) a := by
  rw [premise,w.allAt]
  apply forall_congr'
  intro x
  rw [w.impAt,w.memAt,w.here,w.other _ _ (inputZero n),w.here,w.uniquenessAt h b]

end LTF.DESCENT.World
