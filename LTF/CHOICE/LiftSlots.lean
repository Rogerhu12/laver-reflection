import LTF.CHOICE.LiftStock

/-! One ground graph lists all admissible names over the whole tail. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {A : Parameters X}
  {tail levels direct d k l n : X}

namespace Stock

structure Data (D : Network P) (A : Parameters X) (levels i : X) (Q : Poset r)
    (d k l t : X) : Prop where
  base : ∀ b, Reads r D.bases i b ↔ b = Q.base
  order : ∀ g, Reads r D.orders i g ↔ g = Q.graph
  params : Params A r i d k l
  level : ∀ a, Reads r levels i a ↔ a = t

theorem Data.fits (a : Data D A levels i Q d k l t) :
    Fits D levels i n ↔ Ladder.Level r t Q.base n := by
  constructor
  · rintro ⟨u,b,h,j,z⟩
    rwa [(a.level u).mp h,(a.base b).mp j] at z
  exact fun h => ⟨_,_,(a.level _).mpr rfl,(a.base _).mpr rfl,h⟩

theorem Data.test (a : Data D A levels i Q d k l t) (R : X → X → Quad X → Prop) :
    Test D A R i n ↔ R Q.base Q.graph (n,l,k,d) := by
  constructor
  · rintro ⟨b,g,d',k',l',u,v,w,x,y,z⟩
    rwa [(a.base b).mp u,(a.order g).mp v,(a.params.sizes _).mp w,
      (a.params.keys _).mp x,(a.params.allowed _).mp y] at z
  exact fun h => ⟨_,_,_,_,_,(a.base _).mpr rfl,(a.order _).mpr rfl,
    (a.params.sizes _).mpr rfl,(a.params.keys _).mpr rfl,(a.params.allowed _).mpr rfl,h⟩

def Slots (D : Network P) (A : Parameters X) (tail levels f : X) :=
  ∀ {i d k l t : X} {Q : Poset r}, r i tail → Data D A levels i Q d k l t →
    ∀ n, Reads r f i n ↔ Ladder.Level r t Q.base n ∧
      ∀ {H : Q.Cond → Prop} (C : Q.Context H), Condition C.mem (C.eval d) (C.eval k)
        (C.eval l) (C.eval n)

theorem slots (S : Sets r) (w : Rich r) (D : Network P) (A : Parameters X)
    (tail levels : X) : ∃ f, Slots D A tail levels f := by
  obtain ⟨R,dp,ok⟩ := (conditionFormula r).atTop S w
  obtain ⟨u,b⟩ := bound S D levels
  have d : Formula r (fun i n => Fits D levels i n ∧ Test D A R i n) := by
    intro Δ instScope i n hi hn
    exact .both (fitsFormula D levels hi hn) (testFormula D A dp hi hn)
  obtain ⟨f,_,h⟩ := S.pack (P := fun i n => Fits D levels i n ∧ Test D A R i n) d tail u
  refine ⟨f,?_⟩
  intro i d' k l t Q m g n
  rw [h,and_iff_right m]
  constructor
  · rintro ⟨_,a,v⟩
    exact ⟨g.fits.mp a,(ok Q _).mp ((g.test R).mp v)⟩
  rintro ⟨a,v⟩
  have z := g.fits.mpr a
  exact ⟨b i n z,z,(g.test R).mpr ((ok Q (n,l,k,d')).mpr v)⟩

end Stock
#print axioms Stock.slots
end LTF.CHOICE.Lift
