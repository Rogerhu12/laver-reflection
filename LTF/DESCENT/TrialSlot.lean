import LTF.DESCENT.Tests
import LTF.DESCENT.Logical

/-! Move a represented class to the input position of separation.
Save the previous value at zero in a parameter outside the span. Two
local binders then copy the argument and restore the saved value.
The original matrix is used verbatim, including nonstandard binders. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.DESCENT.Code
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
variable {M X : Type} [Ops M] [IsPA M] (w : World M X) {p i j n : M}

def copySlot (i j p : M) := someF i (conj (equal i j) p)

theorem wfCopySlot (i j : M) (h : WF p) : WF (copySlot i j p) :=
  wfSome _ (wfConj (wfEqIntro _ _) h)

theorem copySlotAt (ne : i ≠ j) (p e : M) :
    w.holds (copySlot i j p) e ↔ w.holds p (w.put e i (w.value e j)) := by
  rw [copySlot,w.someAt]
  simp only [w.conjAt,w.eqAt,w.here,w.other _ _ (Ne.symm ne)]
  exact ⟨fun ⟨_,eq,h⟩ => eq ▸ h,fun h => ⟨_,rfl,h⟩⟩

theorem atZero (hp : WF p) (bd : Span.Bound p n) (e i : M) :
    ∃ q f, WF q ∧ ∀ x, w.test q f x ↔ w.atSlot p e i x := by
  by_cases iz : i = num 0
  · subst i
    exact ⟨p,e,hp,fun _ => Iff.rfl⟩
  let k := pair i n
  have ik : i ≠ k := by
    have l : lt i k := fst_lt_pair ..
    intro eq
    rw [eq] at l
    exact lt_irrefl _ l
  have zk : num 0 ≠ k := by
    have l : lt (num 0) k := pair_pos ..
    intro eq
    rw [eq] at l
    exact lt_irrefl _ l
  let a := w.value e (num 0)
  let f := w.put e k a
  refine ⟨copySlot i (num 0) (copySlot (num 0) k p),f,
    wfCopySlot _ _ (wfCopySlot _ _ hp),?_⟩
  intro x
  rw [test,w.copySlotAt iz,w.here,w.copySlotAt zk,w.other _ _ (Ne.symm ik),
    w.other _ _ (Ne.symm zk)]
  have saved : w.value f k = a := w.here _ _ _
  rw [saved,w.swap hp iz]
  have restored : w.Same p (w.put (w.put f (num 0) x) (num 0) a) e := by
    have same : w.Same p f e := (Same.refl w p e).high hp bd (le_of_lt (snd_lt_pair i n)) a
    intro j hj
    by_cases eq : j = num 0
    · subst j
      exact w.here _ _ _
    rw [w.other _ _ eq,w.other _ _ eq]
    exact same j hj
  exact (restored.both i x).truth hp

theorem slicesFromZero (cut : ∀ p, WF p → ∀ e, G.Slice w.mem (w.test p e)) :
    ∀ P, w.Represented P → G.Slice w.mem P := by
  rintro P ⟨p,e,i,hp,r⟩
  obtain ⟨n,bd⟩ := RULES.RawRun.total B.Raw.span p
  obtain ⟨q,f,hq,read⟩ := w.atZero hp bd e i
  have eq : w.test q f = P := funext (fun x => propext ((read x).trans (r x)))
  rw [← eq]
  exact cut q hq f

#print axioms slicesFromZero
end LTF.DESCENT.World
