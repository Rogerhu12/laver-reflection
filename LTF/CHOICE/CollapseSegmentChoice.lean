import LTF.CHOICE.CollapseTerminal

/-! Restricting a well-order to pairs of members places the new
relation itself below the cut. It then pulls back to the segment. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  {B : Base s} {δ A W : Y} {a w : X} {M : Y → Y → Prop}

theorem wellBack (I : Initial r s i) (h : WellOrdered s (i a) (i w)) :
    WellOrdered r a w := by
  constructor
  · intro x y mx my
    rcases h.compare _ _ ((I.edge _ _).mp mx) ((I.edge _ _).mp my) with e|u|v
    · exact .inl (I.inject _ _ e)
    · exact .inr (.inl ((oldRead I).mpr u))
    exact .inr (.inr ((oldRead I).mpr v))
  intro u sub ne
  obtain ⟨x,mx⟩ := ne
  have low : Sub s (i u) (i a) := by
    intro y my
    obtain ⟨z,mz,rfl⟩ := (initialTrace I _ _).mp my
    exact (I.edge _ _).mp (sub z mz)
  obtain ⟨y,my,k⟩ := h.least _ low ⟨i x,(I.edge _ _).mp mx⟩
  obtain ⟨z,mz,rfl⟩ := (initialTrace I _ _).mp my
  exact ⟨z,mz,fun q l e => k _ ((I.edge _ _).mp l) (I.read_up e)⟩

theorem WellOrdered.low (h : WellOrdered s A W) (lim : Limit s δ) (m : s A (B.stage δ)) :
    ∃ v, s v (B.stage δ) ∧ WellOrdered s A v := by
  obtain ⟨H,u⟩ := levels (B.stageAt lim.1)
  obtain ⟨j,U,mj,l,t⟩ := (u.rule _ _ u.atEnd _).mp m
  obtain ⟨k,R,mk,q,o⟩ := u.pairBox B.toSets lim mj l m
  obtain ⟨v,p,e⟩ := B.toSets.pack (readFormula s W) A A
  refine ⟨v,(u.rule _ _ u.atEnd _).mpr ⟨k,R,mk,q,?_⟩,?_,?_⟩
  · intro z mz
    obtain ⟨x,y,mx,d⟩ := p z mz
    have my := ((e x y).mp ⟨z,mz,d⟩).2.1
    obtain ⟨z',mz',d'⟩ := o _ _ (t x mx) my
    rwa [B.toSets.pairEq d d']
  · intro x y mx my
    rcases h.compare x y mx my with b|b|b
    · exact .inl b
    · exact .inr (.inl ((e _ _).mpr ⟨mx,my,b⟩))
    exact .inr (.inr ((e _ _).mpr ⟨my,mx,b⟩))
  intro a sub ne
  obtain ⟨x,mx,q'⟩ := h.least a sub ne
  exact ⟨x,mx,fun y my g => q' y my ((e _ _).mp g).2.2⟩

theorem Stages.segmentWell (u : Stages B δ M) (reg : Regular s δ)
    (I : Initial r s i) (rangeEq : ∀ y, s y (B.stage δ) ↔ ∃ x, i x = y)
    (x : X) : ∃ v, WellOrdered r x v := by
  have m := (rangeEq (i x)).mpr ⟨x,rfl⟩
  obtain ⟨W,o⟩ := u.wellOrder reg _ m
  obtain ⟨v,mv,h⟩ := o.low reg.limit m
  obtain ⟨f,rfl⟩ := (rangeEq v).mp mv
  exact ⟨f,wellBack I h⟩

#print axioms Stages.segmentWell
end LTF.CHOICE.Collapse
