import LTF.TOP3.FiniteNames
import LTF.TOP3.OffsetRank

/-!
Low rows can use tests with parameters in the ambient cut. Applying
this to the ambient membership test suffices for closure under subsets.
The same argument with the well-foundedness test supplies an element
of the bottom cut even if its given raw label is ill-founded.
-/
namespace LTF.TOP3.Offset.Family
open LTF.A.Model
open LTF.G (W Level)
structure StageTests {M : Type} [Ops M] (A : Family M) (t : M) : Prop where
  specific : A.Checks t atOrdinal.body
  bounds : A.Checks t bounding.body
  stages : A.Checks t shelter.body

namespace Catalog
variable {M : Type} [Ops M] [IsPA M] {A : Family M} {i t : M}
  {a : I.Levels} {ρ : Fin 8 → M} {L : Level (A.rel t)} {R : Reading a ρ L.mem}
  (C : A.Catalog t)
include C

theorem trim (rise : A.Rises t) (it : le i t)
    {P : A.Tag t → Prop} (name : A.NamedAt t P)
    (y : A.Tag t) (old : A.cut i y.val) :
    ∃ z : A.Tag t, A.cut i z.val ∧
      ∀ x, A.rel t x z ↔ A.rel t x y ∧ P x := by
  obtain ⟨q,read⟩ := name y
  obtain ⟨b,lo,row⟩ := C.rows i it q y.val old
  refine ⟨A.embed rise it (le_refl t) ⟨b,lo⟩,lo,fun x => ?_⟩
  exact (row x.val).trans
    ⟨fun e => ⟨e.1,(read x e.1).mp e.2⟩,fun e => ⟨e.1,(read x e.1).mpr e.2⟩⟩

theorem subset (D : A.Presents L R) (rise : A.Rises t) (it : le i t)
    {U : L.World} (row : ∀ X, L.mem X U ↔ ∃ b, A.cut i b ∧ R.link b X) :
    Stage.Full L.mem U := by
  intro Y yu X sub
  obtain ⟨b,old,name⟩ := (row _).mp yu
  obtain ⟨bt,hy,rfl⟩ := (D.linked _ _).mp name
  let y : A.Tag t := ⟨b,bt⟩
  obtain ⟨z,low,e⟩ := C.trim rise it (C.memberName L X) y old
  have hz : W (A.rel t) z := by
    apply W.up
    intro u g
    obtain ⟨hu,_⟩ := ((e u).mp g).2
    exact hu
  have eq : L.cls z hz = X := by
    apply L.extensional
    intro Z
    constructor
    · intro m
      obtain ⟨u,hu,d,rfl⟩ := L.mem_cls.mp m
      obtain ⟨_,m⟩ := ((e u).mp d).2
      exact m
    · intro m
      obtain ⟨u,hu,d,rfl⟩ := L.mem_cls.mp (sub Z m)
      exact L.edge ((e u).mpr ⟨d,hu,m⟩)
  exact (row X).mpr ⟨z.val,low,(D.linked _ _).mpr ⟨z.property,hz,eq⟩⟩

theorem nonempty (D : A.Presents L R) (rise : A.Rises t)
    (raw : ∃ b, A.cut (num 0) b) {U : L.World}
    (row : ∀ X, L.mem X U ↔ ∃ b, A.cut (num 0) b ∧ R.link b X) :
    ∃ X, L.mem X U := by
  obtain ⟨b,old⟩ := raw
  let y := A.embed rise (zero_le t) (le_refl t) ⟨b,old⟩
  obtain ⟨z,lo,e⟩ := C.trim rise (zero_le t) C.goodName y old
  have hz : W (A.rel t) z := W.up (fun u g => ((e u).mp g).2)
  exact ⟨L.cls z hz,(row _).mpr ⟨z.val,lo,(D.linked _ _).mpr ⟨z.property,hz,rfl⟩⟩⟩

theorem base (D : A.Presents L R) (F : A.Filters t)
    (tests : A.StageTests t) (raw : ∃ b, A.cut (num 0) b) :
    ∃ U : L.World, TOP2.RankBound L.mem U ∧
      (∃ b, A.cut (S (num 0)) b ∧ R.link b U) ∧
      ∀ X, L.mem X U ↔ ∃ b, A.cut (num 0) b ∧ R.link b X := by
  obtain ⟨b,lo,h⟩ := F.start D
  let U := h.obj R
  have row (X : L.World) : L.mem X U ↔ ∃ b, A.cut (num 0) b ∧ R.link b X :=
    h.member R X
  have zero := zero_le t
  have checks := inStage (tests.specific.reflect D F.rise zero row)
    (tests.bounds.reflect D F.rise zero row) (tests.stages.reflect D F.rise zero row)
  obtain ⟨_,_,l,s⟩ := Stage.identifyAt (C.stageCuts L) (C.minimal L)
    (fun {_ _} f => L.extensional f) (C.worldRows L) (F.closed D zero row)
    (C.subset D F.rise zero row) checks (C.nonempty D F.rise raw row)
  exact ⟨U,TOP2.rankBound l s,⟨b,lo,h.names R⟩,row⟩

#print axioms subset
#print axioms base
end Catalog
end LTF.TOP3.Offset.Family
