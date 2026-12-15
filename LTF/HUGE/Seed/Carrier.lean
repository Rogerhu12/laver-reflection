import LTF.HUGE.Seed.Maps

/-! Take the direct image of the terminal cardinal as a subset of its image under the embedding. Separate the derived ultrafilter from the *full* iterated powerset. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c d f g i j k l m n p q s t u v w x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

variable {E : Shift r V W e} {I U K D : X}
def Direct (r : X → X → Prop) (e t s : X) :=
  ∀ y, r y s ↔ ∃ x, r x t ∧ Reads r e x y

structure Carrier (E : Shift r V W e) (t I s U : X) : Prop where
  low : r t V
  power : Power r t I
  image : Direct r e t s
  test : ∀ a, r a U ↔ G.Sub r a I ∧ ∃ b, Reads r e a b ∧ r s b

namespace Shift
variable (S : Shift r V W e)

theorem carrier (m : r t V) : ∃ I s U, Carrier S t I s U := by
  have Z := S.src.sets
  obtain ⟨T,hT⟩ := S.total m
  let P := fun y => ∃ x, r x t ∧ Reads r e x y
  have dp : TypedPure r id P := by
    unfold P
    apply TypedPure.ex
    exact .both (.mem .top (.param t)) (.reads (.param e) .top (.wk .root))
  obtain ⟨s,hs⟩ := Z.cut _ dp T
  have image : Direct r e t s := by
    intro y
    apply (hs y).trans
    exact ⟨And.right,fun h => ⟨by
      obtain ⟨x,mx,l⟩ := h
      exact (S.edge l hT).mp mx,h⟩⟩
  obtain ⟨I,mi,p⟩ := S.src.powerOf m
  obtain ⟨B,_,b⟩ := S.src.powerOf mi
  let Q := fun a => ∃ y, Reads r e a y ∧ r s y
  have dq : TypedPure r id Q := by
    unfold Q
    apply TypedPure.ex
    exact .both (.reads (.param e) (.wk .root) .top) (.mem (.param s) .top)
  obtain ⟨U,hU⟩ := Z.cut _ dq B
  exact ⟨I,s,U,m,p,image,fun a => (hU a).trans (and_congr_left fun _ => b a)⟩
end Shift

namespace Carrier
variable (C : Carrier E t I s U)
include C

theorem carrierLow : r I V := E.src.power C.low C.power
theorem subsets (h : r a U) : G.Sub r a I := ((C.test a).mp h).1
theorem lowOf (h : r a U) : r a V := E.src.subset C.carrierLow (C.subsets h)
theorem ultraLow : r U V := by
  obtain ⟨B,m,u⟩ := E.src.powerOf C.carrierLow
  exact E.src.subset m fun a h => (u a).mpr (C.subsets h)

theorem mem_iff (small : G.Sub r a I) (h : Reads r e a b) : r a U ↔ r s b := by
  apply (C.test a).trans
  constructor
  · rintro ⟨_,d,k,g⟩
    rwa [← E.unique k h]
  exact fun v => ⟨small,b,h,v⟩

theorem member (h : r a U) (u : Reads r e a b) : r s b :=
  (C.mem_iff (C.subsets h) u).mp h

theorem inImage (h : Reads r e I b) : r s b := by
  obtain ⟨T,u⟩ := E.total C.low
  apply ((E.power u h).mp C.power s).mpr
  intro y m
  obtain ⟨x,l,k⟩ := (C.image y).mp m
  exact (E.edge k u).mp l

theorem full : r I U := by
  obtain ⟨J,h⟩ := E.total C.carrierLow
  exact (C.mem_iff (fun _ m => m) h).mpr (C.inImage h)

#print axioms full
end Carrier

end LTF.HUGE.Standard.Seed
