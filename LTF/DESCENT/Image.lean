import LTF.DESCENT.Uniqueness

/-! In the last existential the order of updates is reversed. Use the
free-name lemma before reading the right hand side as the image of
the same binary relation as in the functionality test. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.DESCENT.Code
open LTF.LA2.Checker (WF)
open LTF.B.Raw.ZACode (scheme sepA replA)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X) {p n z q : M}

def imageBody (n p : M) :=
  let x := num 0
  let y := num 1
  someF (output n) (each y (equiv (member y (output n))
    (someF x (conj (member x (input n)) p))))

theorem reversed (h : WF p) (b : Span.Bound p n) (e : M) (a t y x : X) :
    w.holds p (w.put (w.put (w.put (w.put e (input n) a) (output n) t)
      (num 1) y) (num 0) x) ↔ w.binary p e x y := by
  have old := ((w.lowPair h b e a t).both (num 1) y).both (num 0) x
  exact (old.truth h).trans (w.swap h oneZero e y x)

theorem imageAt (h : WF p) (b : Span.Bound p n) (e : M) (a : X) :
    w.holds (imageBody n p) (w.put e (input n) a) ↔
      G.Row w.mem (G.ImageOf w.mem (w.binary p e) a) := by
  rw [imageBody,w.someAt]
  apply exists_congr
  intro t
  rw [w.allAt]
  apply forall_congr'
  intro y
  simp only [G.ImageOf,w.equivAt,w.memAt,w.someAt,w.conjAt,w.reversed h b,
    w.here,w.other _ _ (outputOne n),w.other _ _ (inputZero n),
    w.other _ _ (inputOne n),w.other _ _ (inputOutput n)]

theorem replacementAt (h : WF p) (b : Span.Bound p n) (e : M) :
    w.holds (replacement n p) e ↔
      ∀ a, G.FunctionalOn w.mem (w.binary p e) a →
        G.Row w.mem (G.ImageOf w.mem (w.binary p e) a) := by
  change w.holds (each (input n) (arrow (premise n p) (imageBody n p))) e ↔ _
  simp only [w.allAt,w.impAt,w.premiseAt h b,w.imageAt h b]

theorem replacementOutput (h : Runs (scheme 8 replA) (pair z q) (num 1))
    (image : ∀ p, WF p → ∀ e a, G.FunctionalOn w.mem (w.binary p e) a →
      G.Row w.mem (G.ImageOf w.mem (w.binary p e) a)) : w.Valid q := by
  obtain ⟨p,n,_,hp,b,close⟩ := readRepl h
  exact w.close close (fun e => (w.replacementAt hp b e).mpr (image p hp e))

end LTF.DESCENT.World
