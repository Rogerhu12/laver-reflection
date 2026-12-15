import LTF.HUGE.Seed.Carrier
import LTF.HUGE.Seed.Concentration

/-! For every initial segment of the terminal cardinal the restriction of the same embedding is a set order isomorphism onto the trace of the seed. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c d f g i j k l m n p q s t u v w x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

variable {E : Shift r V W e} {I U K D : X}
namespace Carrier
variable (C : Carrier E t I s U)
include C

theorem trace (sub : G.Sub r b t) (h : Reads r e b c) : TraceType r s c b := by
  have Z := E.src.sets
  obtain ⟨u,d⟩ := Z.cut (fun z => r z c) (.mem .root (.param c)) s
  have p : Collapse.Formula r (Reads r e) := by
    intro Γ inst i x v w
    exact .reads (.param e) v w
  have total : ∀ x, r x b → ∃ y, r y u ∧ Reads r e x y := by
    intro x m
    obtain ⟨y,g⟩ := E.total (E.src.down (E.dom h) m)
    exact ⟨y,(d y).mpr ⟨(C.image y).mpr ⟨x,sub _ m,g⟩,(E.edge g h).mp m⟩,g⟩
  obtain ⟨f,g,read⟩ := (Z.base t).toSets.collect p total
    (fun _ _ _ _ _ _ a z => E.unique a z)
  have value {i y : X} (k : Reads r f i y) := ((read i y).mp k).2.2
  refine ⟨u,f,d,⟨⟨g,?_⟩,?_⟩,?_⟩
  · intro y v
    obtain ⟨m,l⟩ := (d y).mp v
    obtain ⟨x,_,k⟩ := (C.image y).mp m
    have mx := (E.edge k h).mpr l
    exact ⟨x,mx,(read x y).mpr ⟨mx,v,k⟩⟩
  · exact fun _ _ _ _ _ k => E.inj (value k.1) (value k.2)
  exact fun _ _ _ _ _ _ k => E.edge (value k.1) (value k.2)

#print axioms trace
end Carrier

end LTF.HUGE.Standard.Seed
