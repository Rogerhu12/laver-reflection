import LTF.CHOICE.LiftReduction

/-! Both presentations generate the same model. -/
namespace LTF.CHOICE.Lift
open LTF.G Collapse Collapse.Valuation
variable {X : Type} {r : X → X → Prop} {P Q : Poset r} {H : P.Cond → Prop} {S : Base r}

theorem Reduction.realize (D : Reduction P Q) (S : Base r) (C : P.Context H)
    (E : Q.Context (D.image H)) :
    ∃ i, Initial E.mem C.mem i ∧ (∀ y, ∃ x, i x = y) ∧
      ∀ x, i (E.check S x) = C.check S x := by
  obtain ⟨U,u⟩ := C.checkedFilter S
  have h : FilterSet P H C.mem (C.check S) U := u
  obtain ⟨V,e⟩ := D.graph.project (C.initial S) (C.base S).toSets h
  have g : FilterSet Q (D.image H) C.mem (C.check S) V := e
  let i := extend E (C.initial S) (C.base S) g
  have m : Initial E.mem C.mem i := liftInitial E (C.initial S) (C.base S) g
  have k : ∀ x, i (E.check S x) = C.check S x := liftCheck E S (C.initial S) (C.base S) g
  refine ⟨i,m,?_,k⟩
  apply Valuation.onto S C m (E.base S)
  · exact fun x => ⟨_,k x⟩
  obtain ⟨F,b⟩ := D.previous S C.gen E
  have l := b.up m
  have eq : (fun x => i (E.check S x)) = C.check S := funext k
  rw [eq] at l
  exact ⟨F,l⟩

theorem regularOfOnto {Y : Type} {s : Y → Y → Prop} {j : X → Y} {d : X}
    (h : Initial r s j) (onto : ∀ y, ∃ x, j x = y) (reg : Regular r d) : Regular s (j d) := by
  refine ⟨⟨initialOrdinal h _ reg.limit.1,?_,?_⟩,?_⟩
  · exact fun emp => reg.limit.2.1 (fun x m => emp _ ((h.edge _ _).mp m))
  · intro u mu
    obtain ⟨x,rfl⟩ := h.down d u mu
    obtain ⟨y,my,l⟩ := reg.limit.2.2 x ((h.edge _ _).mpr mu)
    exact ⟨_,(h.edge _ _).mp my,(h.edge _ _).mp l⟩
  intro u mu f m
  obtain ⟨x,rfl⟩ := h.down d u mu
  obtain ⟨t,rfl⟩ := onto f
  obtain ⟨b,mb,l⟩ := reg.bound x ((h.edge _ _).mpr mu) t (((tvOfOnto h onto).mapsAt _ _ _).mpr m)
  refine ⟨_,(h.edge _ _).mp mb,?_⟩
  intro v y w
  obtain ⟨p,q,_,rfl,k⟩ := oldEntry h w
  exact (h.edge _ _).mp (l p q k)

#print axioms Reduction.realize
end LTF.CHOICE.Lift
