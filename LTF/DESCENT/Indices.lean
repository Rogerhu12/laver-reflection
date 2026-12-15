import LTF.DESCENT.Coincidence

/-! The two input variables, the two set binders and the temporary
used by uniqueness are distinct where their scopes overlap. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6
open LTF.DESCENT.Code
open LTF.LA2.Checker (WF)

variable {M X : Type} [Ops M] [IsPA M] {p n : M}

namespace Code

private theorem different {i j : M} (h : lt i j) : i ≠ j := by
  rintro rfl
  exact lt_irrefl _ h

theorem zeroOne : (num 0 : M) ≠ num 1 := different zero_lt_one
theorem oneZero : (num 1 : M) ≠ num 0 := Ne.symm zeroOne
theorem inputBound (n : M) : le n (input n) := le_add_right _ _
theorem outputBound (n : M) : le n (output n) := le_trans (inputBound n) (le_add_right _ _)
theorem auxiliaryBound (n : M) : le n (auxiliary n) := le_add_right _ _

private theorem oneSmall (n : M) : lt (num 1) (input n) :=
  lt_of_lt_of_le (num_lt.mpr (by decide : 1 < 2)) (le_add_left n _)
private theorem oneLess (n : M) : lt (num 1) (output n) :=
  lt_of_lt_of_le (oneSmall n) (le_add_right _ _)
theorem inputZero (n : M) : input n ≠ num 0 := Ne.symm (different (lt_trans zero_lt_one (oneSmall n)))
theorem inputOne (n : M) : input n ≠ num 1 := Ne.symm (different (oneSmall n))
theorem outputZero (n : M) : output n ≠ num 0 := Ne.symm (different (lt_trans zero_lt_one (oneLess n)))
theorem outputOne (n : M) : output n ≠ num 1 := Ne.symm (different (oneLess n))
theorem inputOutput (n : M) : input n ≠ output n :=
  different (lt_add_of_pos_right _ zero_lt_one)
theorem auxOne (n : M) : auxiliary n ≠ num 1 :=
  Ne.symm (different (lt_of_lt_of_le (num_lt.mpr (by decide : 1 < 4)) (le_add_left n _)))

end Code

namespace World
variable (w : World M X)

def Same (w : World M X) (p e f : M) :=
  ∀ i, Occurs i p → w.value e i = w.value f i

namespace Same
variable {w} {e f i : M}

theorem refl (w : World M X) (p e : M) : w.Same p e e := fun _ _ => rfl

theorem high (a : w.Same p e f) (h : WF p) (b : Span.Bound p n) (l : le n i) (x : X) :
    w.Same p (w.put e i x) f := by
  intro j hj
  have r : j ≠ i := by
    rintro rfl
    exact RULES.RawTree.absentNotFree (Span.absent h b l) hj
  exact (w.other e x r).trans (a j hj)

theorem both (a : w.Same p e f) (i : M) (x : X) :
    w.Same p (w.put e i x) (w.put f i x) := by
  intro j hj
  by_cases r : j = i
  · subst j
    rw [w.here,w.here]
  rw [w.other e x r,w.other f x r]
  exact a j hj

theorem truth (a : w.Same p e f) (h : WF p) : w.holds p e ↔ w.holds p f :=
  w.agree h e f a

end Same

theorem lowPair (h : WF p) (b : Span.Bound p n) (e : M) (a t : X) :
    w.Same p (w.put (w.put e (input n) a) (output n) t) e :=
  ((Same.refl w p e).high h b (inputBound n) a).high h b (outputBound n) t

end World
end LTF.DESCENT
