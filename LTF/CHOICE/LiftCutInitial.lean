import LTF.CHOICE.LiftCascade

/-! Restriction is absolute for transitive source and target ranks.
This lets the partial elementary map act on ground condition graphs. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X Y Z : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {t : Z → Z → Prop} {J : X → Y} {I : X → Z} {x y z i : X}

namespace Stock

theorem initialTrim (D : Initial r s J) :
    Trim r i x y ↔ Trim s (J i) (J x) (J y) := by
  constructor
  · intro h z
    constructor
    · intro k
      obtain ⟨a,rfl⟩ := D.down _ _ k
      obtain ⟨m,j,n,l,o⟩ := (h a).mp ((D.edge a y).mpr k)
      exact ⟨(D.edge _ _).mp m,J j,J n,(D.edge _ _).mp l,D.pair_up o⟩
    rintro ⟨m,j,n,l,o⟩
    obtain ⟨a,rfl⟩ := D.down _ _ m
    obtain ⟨u,v,rfl,rfl,q⟩ := D.pair_down o
    exact (D.edge _ _).mp ((h a).mpr ⟨(D.edge _ _).mpr m,u,v,(D.edge _ _).mpr l,q⟩)
  intro h z
  constructor
  · intro k
    obtain ⟨m,j,n,l,o⟩ := (h (J z)).mp ((D.edge _ _).mp k)
    obtain ⟨u,v,rfl,rfl,q⟩ := D.pair_down o
    exact ⟨(D.edge _ _).mpr m,u,v,(D.edge _ _).mpr l,q⟩
  rintro ⟨m,j,n,l,o⟩
  exact (D.edge _ _).mpr ((h _).mpr
    ⟨(D.edge _ _).mp m,J j,J n,(D.edge _ _).mp l,D.pair_up o⟩)

theorem initialRead (D : Initial r s J) :
    Reads r z x y ↔ Reads s (J z) (J x) (J y) := by
  refine ⟨D.read_up,?_⟩
  rintro ⟨p,m,h⟩
  obtain ⟨a,rfl⟩ := D.down _ _ m
  obtain ⟨u,v,l,k,q⟩ := D.pair_down h
  rw [D.inject _ _ l,D.inject _ _ k] at q
  exact ⟨a,(D.edge _ _).mpr m,q⟩

end Stock
#print axioms Stock.initialTrim
end LTF.CHOICE.Lift
