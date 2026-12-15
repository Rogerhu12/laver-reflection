import LTF.CHOICE.Scope
import LTF.CHOICE.LiftTailMeet
import LTF.CHOICE.CollapseProject

/-! The prefix extension embeds by evaluation in the total extension.
This works for projections whose graphs are only specified on conditions. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {G : L.Cond → Prop} {C : P.Context (π.project G)}


open Collapse.Valuation

theorem Stored.groundMap (e : Stored π cut) (S : Base r) :
    Collapse.GroundMap L P π.down := by
  have dp : Collapse.Formula r (Reads r cut) := by
    intro Γ instScope x y hx hy
    exact TypedPure.reads (.param cut) hx hy
  have total (x : X) (l : r x L.base) : ∃ y, r y P.base ∧ Reads r cut x y :=
    ⟨_,(π.down ⟨x,l⟩).property,(e ⟨x,l⟩ _).mpr rfl⟩
  have one (x : X) (l : r x L.base) (a b : X) (_ : r a P.base) (_ : r b P.base)
      (u : Reads r cut x a) (v : Reads r cut x b) : a = b :=
    ((e ⟨x,l⟩ a).mp u).symm.trans ((e ⟨x,l⟩ b).mp v)
  obtain ⟨f,m,k⟩ := S.toSets.collect dp total one
  refine ⟨f,m,?_⟩
  intro p y
  rw [k,e]
  exact ⟨fun h => h.2.2,fun l => ⟨p.property,l ▸ (π.down p).property,l⟩⟩

structure Over (C : P.Context (π.project G)) (S : Base r) (J : L.Context G)
    (i : C.Universe → J.Universe) : Prop where
  initial : Initial C.mem J.mem i
  check : ∀ x, i (C.check S x) = J.check S x
  filter : ∃ F, FilterSet P (π.project G) J.mem (J.check S) F ∧
    ∀ x, i (C.eval x) = val (J.base S) F (J.check S x)

theorem over (e : Stored π cut) (C : P.Context (π.project G)) (S : Base r) (J : L.Context G) :
    ∃ i, Over C S J i := by
  obtain ⟨U,u⟩ := J.checkedFilter S
  have g : FilterSet L G J.mem (J.check S) U := u
  obtain ⟨F,h⟩ := (e.groundMap S).project (J.initial S) (J.base S).toSets g
  have a : FilterSet P (π.project G) J.mem (J.check S) F := h
  exact ⟨extend C (J.initial S) (J.base S) a, liftInitial C (J.initial S) (J.base S) a,
    liftCheck C S (J.initial S) (J.base S) a, F,a,fun _ => rfl⟩

namespace Residual
variable (R : Residual π C S) {J : L.Context G} {i : C.Universe → J.Universe}

theorem upstairsAt (check : ∀ x, i (C.check S x) = J.check S x) {U : J.Universe} (g : FilterSet L G J.mem (J.check S) U) :
    FilterSet R.tail R.second J.mem i U := by
  intro z
  apply (g z).trans
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨R.name x ⟨x,h,P.order.refl _⟩,⟨x,h,rfl⟩,check x.val⟩
  rintro ⟨p,⟨x,h,e⟩,rfl⟩
  exact ⟨x,h,(check _).symm.trans (congrArg i e)⟩

theorem realizationAt (initial : Initial C.mem J.mem i)
    (check : ∀ x, i (C.check S x) = J.check S x) (E : R.tail.Context R.second) :
    ∃ j, Initial E.mem J.mem j ∧ (∀ y, ∃ x, j x = y) ∧
      ∀ x, j (E.check (C.base S) x) = i x := by
  obtain ⟨U,u⟩ := J.checkedFilter S
  have h := R.upstairsAt check (U := U) u
  let j := extend E initial (J.base S) h
  have l : Initial E.mem J.mem j := liftInitial E initial (J.base S) h
  have k : ∀ x, j (E.check (C.base S) x) = i x := liftCheck E (C.base S) initial (J.base S) h
  refine ⟨j,l,?_,k⟩
  apply onto S J l (E.base (C.base S))
  · exact fun x => ⟨_,(k _).trans (check x)⟩
  obtain ⟨F,b⟩ := E.checkedFilter (C.base S)
  have f : FilterSet R.tail R.second E.mem (E.check (C.base S)) F := b
  refine ⟨F,?_⟩
  intro z
  apply (f.up l z).trans
  constructor
  · rintro ⟨p,⟨x,hx,e⟩,rfl⟩
    exact ⟨x,hx,(check _).symm.trans ((congrArg i e).trans (k _).symm)⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨R.name x ⟨x,hx,P.order.refl _⟩,⟨x,hx,rfl⟩,(k _).trans (check x.val)⟩

theorem upstairs (a : Over C S J i) {U : J.Universe} (g : FilterSet L G J.mem (J.check S) U) :
    FilterSet R.tail R.second J.mem i U := R.upstairsAt a.check g

theorem realization (a : Over C S J i) (E : R.tail.Context R.second) :
    ∃ j, Initial E.mem J.mem j ∧ (∀ y, ∃ x, j x = y) ∧
      ∀ x, j (E.check (C.base S) x) = i x :=
  R.realizationAt a.initial a.check E

end Residual
#print axioms over
#print axioms Residual.realization
end LTF.CHOICE.Lift
