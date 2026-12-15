import LTF.CHOICE.CollapseRecords

/-! In the terminal model the projected filter is exactly the upward
closure of restriction. Graphs need only be correct on conditions. -/
namespace LTF.CHOICE.Collapse
open LTF.G Valuation
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  {a N : X} {D : Records Y} {P L : LTF.CHOICE.Poset r}
  {π : Lift.Projection P.order L.order} {G : L.Cond → Prop}

structure Recorded (D : Records Y) (s : Y → Y → Prop) (i : X → Y)
    (π : Lift.Projection P.order L.order) (G : L.Cond → Prop) (a N : X) : Prop where
  filter : FilterSet L G s i D.filter
  names : D.names = i N
  base : ∀ b, Reads s D.bases (i a) b ↔ b = i P.base
  order : ∀ o, Reads s D.orders (i a) o ↔ o = i P.graph
  cut : ∀ (p : L.Cond) t, D.path s (i a) (i p.val) t ↔ i (π.down p).val = t

theorem Recorded.project (h : Recorded D s i π G a N) (I : Initial r s i) (F : Y) :
    D.atFilter s (i a) F ↔ FilterSet P (π.project G) s i F := by
  have eq (z : Y) :
      (s z (i P.base) ∧ ∃ p t, s p D.filter ∧ D.path s (i a) p t ∧ Reads s (i P.graph) t z) ↔
      ∃ q : P.Cond, π.project G q ∧ i q.val = z := by
    constructor
    · rintro ⟨mz,u,t,mu,c,m⟩
      obtain ⟨x,mx,rfl⟩ := (initialTrace I _ _).mp mz
      obtain ⟨p,hp,rfl⟩ := (h.filter _).mp mu
      rw [← (h.cut p _).mp c] at m
      exact ⟨⟨x,mx⟩,⟨p,hp,(oldRead I).mpr m⟩,rfl⟩
    rintro ⟨q,⟨p,hp,m⟩,rfl⟩
    exact ⟨(I.edge _ _).mp q.property,_,_,(h.filter _).mpr ⟨p,hp,rfl⟩,
      (h.cut p _).mpr rfl,I.read_up m⟩
  constructor
  · rintro ⟨b,o,l,e,k⟩
    rw [(h.base b).mp l,(h.order o).mp e] at k
    exact fun z => (k z).trans (eq z)
  intro k
  exact ⟨_,_,(h.base _).mpr rfl,(h.order _).mpr rfl,fun z => (k z).trans (eq z).symm⟩

#print axioms Recorded.project
end LTF.CHOICE.Collapse
