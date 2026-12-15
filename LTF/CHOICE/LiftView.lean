import LTF.CHOICE.LiftColumns

/-! A network and a single table of coordinate names read from the
history. The image graph is a separate input and plays no role in
the recursive definition of the order. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

variable {D : Policy P} {A : Parameters X} {levels tail direct : X}
  {L Q : Poset r}

namespace Segment
variable (B : Segment D A levels f t L)

structure View (B : Segment D A levels f t L) (N : Network P) (s : X) : Prop where
  route : ∀ (i : Sites r D.tail) (Q : Poset r) (b : Segment D A levels f i.val Q),
    r i.val t → Reports r f i.val Q → Route N i.val b.link
  pool : ∀ i n, r i D.tail → (Reads r s i n ↔ D.names f i n)

theorem view (S : Base r) (image gate : X) :
    ∃ (N : Network P) (s : X), N.image = image ∧ B.View N s := by
  obtain ⟨bases,orders,h⟩ := B.columns S
  obtain ⟨c,_,k⟩ := B.heads
  obtain ⟨s,g⟩ := B.pool
  obtain ⟨t,d⟩ := B.sets.rows.two c c
  have p : Formula r (fun _ x => x = c) := by
    intro Δ instScope i x _ hx
    exact .eq hx (.param c)
  obtain ⟨cuts,_,v⟩ := B.sets.pack (P := fun _ x => x = c) p D.tail t
  let N : Network P := ⟨image,bases,orders,cuts,gate⟩
  refine ⟨N,s,rfl,?_,g⟩
  intro i Q b l e
  obtain ⟨u,z⟩ := h i Q e
  refine ⟨u,z,?_⟩
  intro q x
  apply Iff.trans _ (k _ l Q b q x)
  constructor
  · rintro ⟨y,m,n⟩
    rwa [((v _ _).mp m).2.2] at n
  intro a
  exact ⟨c,(v _ _).mpr ⟨i.property,(d c).mpr (.inl rfl),rfl⟩,a⟩

variable {B} {N : Network P} {s : X}

theorem View.carrier (v : B.View N s) (below : ∀ i, r i D.tail → r i t) (x : X) :
    r x L.base ↔ Stock.Candidate P D.tail D.direct s x := by
  apply (B.last.1 x).trans
  constructor
  · exact fun h => ⟨h.1,h.2.1,fun i n l m => (v.pool i n l).mpr (h.2.2 i n l m).2⟩
  exact fun h => ⟨h.1,h.2.1,fun i n l m => ⟨below i l,(v.pool _ _ l).mp (h.2.2 i n l m)⟩⟩

theorem View.slots (v : B.View N s) (ord : Ordinal r t)
    (below : ∀ i, r i D.tail → r i t) :
    Stock.Slots N A D.tail levels s := by
  intro i d k l u R m a n
  obtain ⟨Q,e,h⟩ := B.prev _ (below i m)
  let b := B.cut (Q := Q) (below i m) (ord.2.1 _ (below _ m)) h
  have z := v.route ⟨i,m⟩ Q b (below _ m) e
  have eqb := (a.base _).mp ((z.base _).mpr rfl)
  have eqg := (a.order _).mp ((z.order _).mpr rfl)
  have eq : Q = R := by
    cases Q
    cases R
    cases eqb
    cases eqg
    rfl
  subst R
  exact (v.pool _ _ m).trans (B.recipe.label e a.params a.level)

end Segment
#print axioms Segment.view
#print axioms Segment.View.slots
end LTF.CHOICE.Lift.Iteration
