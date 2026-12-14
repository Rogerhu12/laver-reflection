import LTF.TOP3.OffsetGraph

/-! T3-R. A parameter from the ambient cut may define the subrow.
Only the row being cut has to be low. -/
namespace LTF.TOP3.Offset.Family
open LTF.A.Model
open LTF.G (Pure W RepresentsMem)
variable {M : Type} [Ops M] [IsPA M] {A : Family M}
  {m i : M} {a : I.Levels} {ρ : Fin 8 → M}
  {L : G.Level (A.rel (top m))} {R : Reading a ρ L.mem}

/-- Cut a well-founded representative in place. The code q was
chosen at the top cut. The PA induction for Rows quantifies over
all codes, so q does not have to be an element of cut i. -/
theorem Recipe.restrict (p : A.Recipe m) (it : le i (top m))
    {x y : A.Tag (top m)} (hx : W (A.rel (top m)) x) (hy : W (A.rel (top m)) y)
    (lo : A.cut i y.val)
    (sub : ∀ Z, L.mem Z (L.cls x hx) → L.mem Z (L.cls y hy)) :
    ∃ z : A.Tag (top m), A.cut i z.val ∧
      ∃ hz : W (A.rel (top m)) z, L.cls z hz = L.cls x hx := by
  have test : Pure (A.rel (top m)) id (fun u => RepresentsMem (A.rel (top m)) u x) :=
    TOP2.Quotient.pureMem .root (.param x)
  obtain ⟨q,read⟩ := p.code _ test y
  have low := A.subrow i p.first (fun j ji => p.advance j (lt_of_lt_of_le ji it))
  obtain ⟨b,old,row⟩ := low q y.val lo
  let z := A.embed p.orbit.rise it (le_refl _) ⟨b,old⟩
  have edge (u : A.Tag (top m)) :
      A.rel (top m) u z ↔ A.rel (top m) u y ∧ RepresentsMem (A.rel (top m)) u x := by
    refine (row u.val).trans ?_
    exact ⟨fun h => ⟨h.1,(read u h.1).mp h.2⟩,
      fun h => ⟨h.1,(read u h.1).mpr h.2⟩⟩
  have hz : W (A.rel (top m)) z :=
    G.W.up (fun u uz => hy.down ((edge u).mp uz).1 L.toRows)
  refine ⟨z,old,hz,L.extensional ?_⟩
  intro Z
  constructor
  · intro k
    obtain ⟨u,hu,uz,rfl⟩ := L.mem_cls.mp k
    exact (L.representsMem (hx := hu) (hy := hx)).mp ((edge u).mp uz).2
  · intro k
    obtain ⟨u,hu,uy,rfl⟩ := L.mem_cls.mp (sub Z k)
    exact L.edge ((edge u).mpr ⟨uy,(L.representsMem (hx := hu) (hy := hx)).mpr k⟩)

/-- Every subset in the ambient quotient of a member of the displayed
cut is itself in the cut. No separate power set witness is required. -/
theorem Recipe.subset (p : A.Recipe m) (D : A.Presents L R)
    (it : le i (top m)) {U : L.World}
    (row : ∀ Y, L.mem Y U ↔ ∃ b, A.cut i b ∧ R.link b Y)
    (Y : L.World) (yl : L.mem Y U) (X : L.World)
    (sub : ∀ Z, L.mem Z X → L.mem Z Y) : L.mem X U := by
  obtain ⟨b,lo,name⟩ := (row Y).mp yl
  obtain ⟨hb,hy,rfl⟩ := (D.linked b Y).mp name
  obtain ⟨x,hx,rfl⟩ := L.rep X
  obtain ⟨z,old,hz,eq⟩ := p.restrict (L := L) it hx hy lo sub
  exact (row _).mpr ⟨z.val,old,(D.linked z.val _).mpr ⟨z.property,hz,eq⟩⟩

#print axioms Recipe.restrict
#print axioms Recipe.subset
end LTF.TOP3.Offset.Family
