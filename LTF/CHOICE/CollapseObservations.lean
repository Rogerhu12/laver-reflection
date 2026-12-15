import LTF.CHOICE.CollapseNested
import LTF.CHOICE.LiftBetween

/-! All parameters for the rank induction are obtained in the
terminal extension from the network and the ground restriction table. -/
namespace LTF.CHOICE.Lift.Iteration.Segment.Frame
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s d : X}
  {B : Segment D A levels f t L} {N : Network P} {G : L.Cond → Prop}
  (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  (S : Base r) (J : L.Context G)

private theorem readUp {Y : Type} {q : Y → Y → Prop} {j : X → Y}
    (I : Initial r q j) {a b g : X} (h : ∀ v, Reads r g a v ↔ v = b) (z : Y) :
    Reads q (j g) (j a) z ↔ z = j b := by
  constructor
  · intro e
    obtain ⟨u,v,l,rfl,k⟩ := oldEntry I e
    rw [I.inject u a l] at k
    exact congrArg j ((h v).mp k)
  rintro rfl
  exact I.read_up ((h b).mpr rfl)

theorem observations (U : X) :
    ∃ R : Records J.Universe, ∀ a : Sites r D.tail,
      Recorded R J.mem (J.check S) (F.atCut limits a) G a.val U := by
  obtain ⟨cuts,h⟩ := F.toFamily.cutTable S
  obtain ⟨H,k⟩ := J.checkedFilter S
  let R : Records J.Universe :=
    ⟨H,J.check S N.bases,J.check S N.orders,J.check S cuts,J.check S U⟩
  have I := J.initial S
  refine ⟨R,?_⟩
  intro a
  refine ⟨k,rfl,readUp I (F.base a),readUp I (F.order a),?_⟩
  intro p y
  constructor
  · rintro ⟨g,v,e⟩
    change Reads J.mem (J.check S cuts) (J.check S a.val) g at v
    obtain ⟨b,o,l,rfl,u⟩ := oldEntry I v
    obtain ⟨x,z,m,rfl,w⟩ := oldEntry I e
    rw [I.inject _ _ l] at u
    rw [I.inject _ _ m] at w
    exact congrArg (J.check S) ((h a p z).mp ⟨o,u,w⟩)
  rintro rfl
  obtain ⟨g,v,e⟩ := (h a p _).mpr rfl
  exact ⟨J.check S g,I.read_up v,I.read_up e⟩

#print axioms observations
end LTF.CHOICE.Lift.Iteration.Segment.Frame
