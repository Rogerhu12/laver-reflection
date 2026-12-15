import LTF.CHOICE.LiftCuts

/-! Realizing the ladder interface on the set order just constructed.
The prefix rules follow from the earlier stages and the definition
of the new order. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {A : Parameters X}
  {tail levels direct d k l n : X}

namespace Stock

variable {x y z : X}

namespace Family
variable (F : Family D tail direct f a)

namespace Initial
variable {F} (h : F.Initial) (S : Base r) (g : X)
  (m : ∀ x y : Point r a, Reads r g x.val y.val ↔ F.Le x y)
  (j : P.Cond → Point r a)
  (image : ∀ (p : P.Cond) y, Reads r D.image p.val y ↔ (j p).val = y)

noncomputable def diagram (B : Base r)
    (hit : ∀ (p : P.Cond) y, Reads r D.image p.val y ↔ (j p).val = y) :
    Ladder D tail (F.projection g m h.earlier) j where
  side := F.side
  into i := h.upper i g m
  onto := h.onto
  chain := h.chain
  route := h.route
  bottom := Classical.choose F.storedHead
  store := Classical.choose_spec F.storedHead
  cuts := Classical.choose (F.cutTable B)
  trim := Classical.choose_spec (F.cutTable B)
  image := hit

theorem rules : (h.diagram g m j S image).Rules where
  value := fun i t y l => ((m t y).mp l).2 i
  start := fun i x y l b => h.earlier i x y l b
  finish := fun t y l b => (m t y).mpr ⟨l,b⟩

variable (c : ∀ i, (h.diagram g m j S image).Coordinate S A i)

theorem admissible (slots : Slots D A tail levels f)
    (lv : ∀ (i : Sites r tail) x, Reads r levels i.val x ↔ x = (c i).level)
    (reg : ∀ b, r b direct → RegularOn r P.base b) :
    (h.diagram g m j S image).Admission c (fun b => r b direct) := by
  have data (i : Sites r tail) :
      Data D A levels i.val (F.side i) (c i).d (c i).k (c i).w (c i).level :=
    ⟨F.base i,F.order i,(c i).params,lv i⟩
  refine ⟨F.apart,fun b l => ⟨h.limits _ l,reg _ l⟩,?_,?_,?_⟩
  · exact fun b l t => ((F.carrier _).mp t.property).2.1 b l
  · intro t i n l
    exact ((slots i.property (data i) n).mp
      (((F.carrier _).mp t.property).2.2 _ _ i.property l)).1
  intro p y e b l v
  have good : Candidate P tail direct f y := by
    refine ⟨⟨p.val,p.property,e⟩,b,?_⟩
    intro i n u k
    exact (slots u (data ⟨i,u⟩) n).mpr ⟨l ⟨i,u⟩ n k,v ⟨i,u⟩ n k⟩
  let t : Point r a := ⟨y,(F.carrier _).mpr good⟩
  exact ⟨t,rfl,F.unique t p e⟩

end Initial
end Family
end Stock
#print axioms Stock.Family.Initial.rules
#print axioms Stock.Family.Initial.admissible
end LTF.CHOICE.Lift
