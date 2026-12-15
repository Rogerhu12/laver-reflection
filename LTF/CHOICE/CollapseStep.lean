import LTF.CHOICE.CollapseSegmentExtension
import LTF.CHOICE.CollapseTransfer

/-! A single collapse jump between two ground ranks. The smaller
quotient, its initial embedding into the left factor extension, and
the short-history comparison are constructed from the ground data. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Z : Type} {r : X → X → Prop} {t : Z → Z → Prop}
  {P Q T : LTF.CHOICE.Poset r} {R : LTF.CHOICE.Poset t}
  {H : P.Cond → Prop} {k m : Z → X} {d A V K L ν W : X} {a δ U Y : Z}
  (f : Factors P Q T) (h : Carries t r k R Q)
  (S : Base t) (B : Base r) (C : Q.Context (f.projection.project H))
  (D : R.Context (h.pre (f.projection.project H))) (E : P.Context H)
  {move : D.Universe → E.Universe}

theorem shiftAt {j : D.Universe → C.Universe}
    (check : ∀ x, j (D.check S x) = C.check B (k x))
    (tv : TVMap D.mem E.mem move)
    (onCheck : ∀ x, move (D.check S x) = E.check B (m x))
    (fix : ∀ x, t x δ → m x = k x) (large : r (k δ) (m δ)) :
    Transfer f C B E D.mem j move (D.check S a) (D.check S δ) := by
  apply fromTV f C B E tv
  · intro x mx
    obtain ⟨u,mu,rfl⟩ := (D.checkTrace S _ _).mp mx
    exact ⟨k u,check u,(onCheck u).trans (congrArg (E.check B) (fix u mu))⟩
  exact ⟨k δ,check δ,by rw [onCheck]; exact ((E.initial B).edge _ _).mp large⟩

theorem jumpAt (lit : Literal f)
    (lim : Limit r ν) (source : RankStage r ν W) (range : ∀ y, r y W ↔ ∃ z, k z = y)
    (strong : ∀ x, r x W → RegularOn r x ν)
    {W' : C.Universe} (target : RankStage C.mem (C.check B ν) W')
    (reg : Regular r d) (dc : BelowDC r d)
    (big : Presents r d K L P) (keys : Product r d ν K)
    (left : Presents r d A L Q) (right : Presents r d V L T)
    (lower : Presents t a U Y R) (reg' : Regular t a) (dc' : BelowDC t a)
    (limit : Limit t δ) (low : t a δ) (eq : k a = d) (pairs : Product t a δ U)
    (allowed : ∀ b, t b δ → ∀ y, t y b → ∀ i u, t i a → OP t i b u → Reads t Y u y)
    (cols : ColumnBounds t r k d ν L) (graph : Restricted t r k m)
    (tv : TVMap D.mem E.mem move) (onCheck : ∀ x, move (D.check S x) = E.check B (m x))
    (onName : ∀ z, E.eval (m z) = move (D.eval z))
    (fix : ∀ x, t x δ → m x = k x) (large : r (k δ) (m δ)) :
    Regular D.mem (D.check S δ) ∧ BelowDC D.mem (D.check S δ) := by
  obtain ⟨j,I,first,check,_,cut⟩ := h.extension S B C D lim source range strong target
  have small := D.smallSide S lower reg' dc' limit low pairs allowed
  have same := (check a).trans (congrArg (C.check B) eq)
  have transfer := shiftAt f h S B C D E (a := a) check tv onCheck fix large
  exact jumpStage f C B E lit reg dc big keys left right (D.base S).toSets small I cut same
    S h.initial ⟨R.base,h.base⟩ (nameCover D) cols graph (fun z => (first z).symm) onName transfer

#print axioms jumpAt
end LTF.CHOICE.Collapse
