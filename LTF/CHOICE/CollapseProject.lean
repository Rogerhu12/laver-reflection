import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseEmbedding
import LTF.CHOICE.CollapseSecond

/-! Projecting an internal filter along a stored map.  This uses
the original order graph, even in a larger transitive model. -/
namespace LTF.CHOICE.Collapse
open LTF.G Valuation
variable {X Y Z : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : Z → Z → Prop}
  {i : X → Y} {j : Y → Z} {P Q T : LTF.CHOICE.Poset r}
  {H : P.Cond → Prop} {F : Y}

theorem composite (I : Initial r s i) (J : Initial s t j) :
    Initial r t (fun x => j (i x)) := by
  refine ⟨fun x y e => I.inject x y (J.inject _ _ e),
    fun x y => (I.edge _ _).trans (J.edge _ _),?_⟩
  intro y z m
  obtain ⟨u,rfl⟩ := J.down _ _ m
  obtain ⟨x,rfl⟩ := I.down _ _ ((J.edge _ _).mpr m)
  exact ⟨x,rfl⟩

theorem Valuation.FilterSet.up (g : FilterSet P H s i F) (J : Initial s t j) :
    FilterSet P H t (fun x => j (i x)) (j F) := by
  intro z
  constructor
  · intro m
    obtain ⟨u,rfl⟩ := J.down _ _ m
    obtain ⟨p,hp,rfl⟩ := (g u).mp ((J.edge _ _).mpr m)
    exact ⟨p,hp,rfl⟩
  rintro ⟨p,hp,rfl⟩
  exact (J.edge _ _).mp ((g _).mpr ⟨p,hp,rfl⟩)

theorem Valuation.FilterSet.old (g : FilterSet P H s i F) (I : Initial r s i) (p : P.Cond) :
    s (i p.val) F ↔ H p := by
  refine ⟨?_,fun h => (g _).mpr ⟨p,h,rfl⟩⟩
  intro m
  obtain ⟨q,hq,e⟩ := (g _).mp m
  have eq : q = p := Subtype.ext (I.inject _ _ e)
  exact eq ▸ hq

def Projected (P Q : LTF.CHOICE.Poset r) (down : P.Cond → Q.Cond)
    (H : P.Cond → Prop) (q : Q.Cond) := ∃ p, H p ∧ Q.order.le (down p) q

theorem GroundMap.project {down : P.Cond → Q.Cond}
    (a : GroundMap P Q down) (I : Initial r s i) (S : Sets s)
    (g : FilterSet P H s i F) :
    ∃ G, FilterSet Q (Projected P Q down H) s i G := by
  obtain ⟨f,_,k⟩ := a
  let R := fun z => ∃ u v, s u F ∧ Reads s (i f) u v ∧ Reads s (i Q.graph) v z
  have dp : TypedPure s id R := by
    unfold R
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param F))
      (.both (TypedPure.reads (.param (i f)) (.wk .top) .top)
        (TypedPure.reads (.param (i Q.graph)) .top (.wk (.wk .root))))
  obtain ⟨G,m⟩ := S.sep _ dp (i Q.base)
  refine ⟨G,?_⟩
  intro z
  apply (m z).trans
  constructor
  · rintro ⟨mz,u,v,mu,e,l⟩
    obtain ⟨x,mx,rfl⟩ := (initialTrace I _ _).mp mz
    obtain ⟨p,hp,rfl⟩ := (g _).mp mu
    obtain ⟨y,w,eq,rfl,b⟩ := oldEntry I e
    rw [I.inject _ _ eq] at b
    rw [← (k p _).mp b] at l
    exact ⟨⟨x,mx⟩,⟨p,hp,(oldRead I).mpr l⟩,rfl⟩
  rintro ⟨q,⟨p,hp,l⟩,rfl⟩
  exact ⟨(I.edge _ _).mp q.property,_,_,(g _).mpr ⟨p,hp,rfl⟩,
    I.read_up ((k p _).mpr rfl),I.read_up l⟩

#print axioms GroundMap.project
end LTF.CHOICE.Collapse
