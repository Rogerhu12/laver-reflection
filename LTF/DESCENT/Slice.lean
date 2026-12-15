import LTF.DESCENT.Indices
import LTF.G.ZF

/-! Read separation after assigning the input set. Every subsequent
assignment is a genuine coded update at the original variable index. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.DESCENT.Code
open LTF.LA2.Checker (WF)
open LTF.B.Raw.ZACode (scheme sepA replA)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X) {p n z q : M}

def test (p e : M) (x : X) := w.holds p (w.put e (num 0) x)
def binary (p e : M) (x y : X) := w.holds p (w.put (w.put e (num 0) x) (num 1) y)

def sliceBody (n p : M) :=
  let x := num 0
  someF (output n) (each x
    (equiv (member x (output n)) (conj (member x (input n)) p)))

theorem sliceFresh (h : WF p) (b : Span.Bound p n) (e : M) (a t x : X) :
    w.holds p (w.put (w.put (w.put e (input n) a) (output n) t) (num 0) x) ↔
    w.test p e x :=
  ((w.lowPair h b e a t).both _ x).truth h

theorem sliceAt (h : WF p) (b : Span.Bound p n) (e : M) (a : X) :
    w.holds (sliceBody n p) (w.put e (input n) a) ↔
      G.Row w.mem (fun x => w.mem x a ∧ w.test p e x) := by
  rw [sliceBody,w.someAt]
  apply exists_congr
  intro t
  rw [w.allAt]
  apply forall_congr'
  intro x
  rw [w.equivAt,w.memAt,w.conjAt,w.memAt,w.sliceFresh h b,w.here,
    w.other _ _ (outputZero n),w.other _ _ (inputZero n),
    w.other _ _ (inputOutput n),w.here,w.here]

theorem separationAt (h : WF p) (b : Span.Bound p n) (e : M) :
    w.holds (separation n p) e ↔ G.Slice w.mem (w.test p e) := by
  change w.holds (each (input n) (sliceBody n p)) e ↔ _
  rw [w.allAt]
  exact forall_congr' (w.sliceAt h b e)

theorem separationOutput (h : Runs (scheme 7 sepA) (pair z q) (num 1))
    (slice : ∀ p, WF p → ∀ e, G.Slice w.mem (w.test p e)) : w.Valid q := by
  obtain ⟨p,n,_,hp,b,close⟩ := readSep h
  exact w.close close (fun e => (w.separationAt hp b e).mpr (slice p hp e))

end LTF.DESCENT.World
