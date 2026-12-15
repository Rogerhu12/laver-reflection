import LTF.CHOICE.CollapseReadPrefix

/-! The prefix embeddings commute, since the maps on checked sets
agree and evaluation is absolute for the common projected filter. -/
namespace LTF.CHOICE.Lift
open LTF.G Collapse Collapse.Valuation
variable {X : Type} {r : X → X → Prop} {P Q L : Poset r}
  {π : Projection P.order L.order} {ρ : Projection Q.order L.order}
  {σ : Projection P.order Q.order} {G : L.Cond → Prop} {S : Base r}
  {C : P.Context (π.project G)} {E : Q.Context (ρ.project G)}
  {J : L.Context G} {i : C.Universe → J.Universe} {j : E.Universe → J.Universe}
  {cut : X}

theorem Over.nested (h : Over C S J i) (k : Over E S J j) (store : Stored σ cut)
    (eq : π.project G = σ.project (ρ.project G)) :
    ∃ f, Initial C.mem E.mem f ∧ (∀ x, f (C.check S x) = E.check S x) ∧
      ∀ x, j (f x) = i x := by
  obtain ⟨F,u⟩ := E.checkedFilter S
  have m : FilterSet Q (ρ.project G) E.mem (E.check S) F := u
  obtain ⟨H,v⟩ := (store.groundMap S).project (E.initial S) (E.base S).toSets m
  have g : FilterSet P (π.project G) E.mem (E.check S) H := by
    rw [eq]
    exact v
  have up : FilterSet P (π.project G) J.mem (J.check S) (j H) := by
    have l := g.up k.initial
    have d : (fun x => j (E.check S x)) = J.check S := funext k.check
    rwa [d] at l
  obtain ⟨T,t,e⟩ := h.filter
  have same : j H = T := (J.base S).ext _ _ (fun z => (up z).trans (t z).symm)
  refine ⟨extend C (E.initial S) (E.base S) g, liftInitial C (E.initial S) (E.base S) g,
    liftCheck C S (E.initial S) (E.base S) g,?_⟩
  intro x
  obtain ⟨a,rfl⟩ := C.rep x
  rw [liftEval,valUp k.initial (E.base S) (J.base S),same,k.check,e]

#print axioms Over.nested
end LTF.CHOICE.Lift
