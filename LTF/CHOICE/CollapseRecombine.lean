import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseProject

/-! Recovering the product generic from its two projections uses
only directedness and separation on the checked carrier. -/
namespace LTF.CHOICE.Collapse
open LTF.G Valuation
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  {P Q T : LTF.CHOICE.Poset r} {H : P.Cond → Prop} {F G : Y}

theorem GroundMap.test {down : P.Cond → Q.Cond} (a : GroundMap P Q down)
    (I : Initial r s i) (F : Y) :
    ∃ D, Unary s D ∧ ∀ p : P.Cond, D (i p.val) ↔ s (i (down p).val) F := by
  obtain ⟨f,m,k⟩ := a
  let D := fun z => ∃ y, Reads s (i f) z y ∧ s y F
  refine ⟨D,?_,?_⟩
  · intro Γ instScope z hz
    unfold D
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param (i f)) (.wk hz) .top) (.mem .top (.param F))
  intro p
  have e := I.read_up ((k p _).mpr rfl)
  refine ⟨?_,fun h => ⟨_,e,h⟩⟩
  rintro ⟨y,q,b⟩
  rwa [single (oldMap I m) e q]

namespace Factors
variable (f : Factors P Q T)

theorem joint (h : P.Ground H) (p : P.Cond) :
    H p ↔ f.projection.project H (f.left p) ∧ Projected P T f.right H (f.right p) := by
  refine ⟨fun m => ⟨⟨p,m,Q.order.refl _⟩,⟨p,m,T.order.refl _⟩⟩,?_⟩
  rintro ⟨⟨u,hu,e⟩,⟨v,hv,d⟩⟩
  obtain ⟨w,hw,l,k⟩ := h.directed hu hv
  exact h.up ((f.order w p).mpr ⟨Q.order.trans ((f.order w u).mp l).1 e,
    T.order.trans ((f.order w v).mp k).2 d⟩) hw

theorem recombine (h : P.Ground H) (I : Initial r s i) (S : Sets s)
    (a : FilterSet Q (f.projection.project H) s i F)
    (b : FilterSet T (Projected P T f.right H) s i G) :
    ∃ U, FilterSet P H s i U := by
  obtain ⟨L,d,l⟩ := f.leftGraph.test I F
  obtain ⟨R,e,k⟩ := f.rightGraph.test I G
  obtain ⟨U,m⟩ := S.sep (fun z => L z ∧ R z) (.both (d .root) (e .root)) (i P.base)
  refine ⟨U,?_⟩
  intro z
  apply (m z).trans
  constructor
  · rintro ⟨mz,x,y⟩
    obtain ⟨u,mu,rfl⟩ := (initialTrace I _ _).mp mz
    let p : P.Cond := ⟨u,mu⟩
    exact ⟨p,(f.joint h p).mpr ⟨(a.old I _).mp ((l p).mp x),
      (b.old I _).mp ((k p).mp y)⟩,rfl⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨u,v⟩ := (f.joint h p).mp hp
  exact ⟨(I.edge _ _).mp p.property,(l p).mpr ((a.old I _).mpr u),
    (k p).mpr ((b.old I _).mpr v)⟩

end Factors
#print axioms Factors.recombine
end LTF.CHOICE.Collapse
