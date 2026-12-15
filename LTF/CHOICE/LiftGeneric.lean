import LTF.CHOICE.Generic
import LTF.CHOICE.LiftTower

/-! Actual filters only enter after all ground comparisons have been
proved. The principal downsets suffice for passing from a dense
comparison to membership, and this property survives projection. -/
namespace LTF.CHOICE.Lift
variable {X Y Z : Type} {A : Order X} {B : Order Y} {C : Order Z}

variable {M : Type} {π : Projection A B} {G : Y → Prop} {H : X → Prop}

structure Saturated (A : Order X) (H : X → Prop) : Prop extends Filter A H where
  close : ∀ {p q}, H p → A.Ensures p q → H q

def Principal (A : Order X) (D : M → X → Prop) :=
  ∀ q, ∃ i, ∀ t, D i t ↔ A.le t q

theorem ofGeneric {D : M → X → Prop} (h : Generic A D H) (principal : Principal A D) :
    Saturated A H := by
  refine ⟨h.toFilter,?_⟩
  intro p q m a
  obtain ⟨i,k⟩ := principal q
  have dense : A.DenseBelow p (D i) := by
    intro t l
    obtain ⟨u,b,c⟩ := a t l
    exact ⟨u,b,(k _).mpr c⟩
  obtain ⟨t,g,v⟩ := h.meetBelow i p m dense
  exact h.up ((k t).mp v) g

def Projection.project (π : Projection A B) (G : Y → Prop) (x : X) :=
  ∃ y, G y ∧ A.le (π.down y) x

theorem Projection.filter (π : Projection A B) (h : Filter B G) :
    Filter A (π.project G) := by
  obtain ⟨p,a⟩ := h.inhabited
  refine ⟨⟨π.down p,p,a,A.refl _⟩,?_,?_⟩
  · rintro s t m ⟨q,e,f⟩
    exact ⟨q,e,A.trans f m⟩
  rintro s t ⟨x,b,c⟩ ⟨y,d,e⟩
  obtain ⟨z,g,i,j⟩ := h.meet b d
  exact ⟨π.down z,⟨z,g,A.refl _⟩,A.trans (π.mono i) c,A.trans (π.mono j) e⟩

/-- Filling the tail by the empty condition. -/
def Projection.Padding (π : Projection A B) :=
  ∀ p, ∃ q, π.down q = p ∧ ∀ t, A.le (π.down t) p → B.le t q

theorem Saturated.project (h : Saturated B G) (π : Projection A B)
    (pad : π.Padding) :
    Saturated A (π.project G) := by
  refine ⟨π.filter h.toFilter,?_⟩
  rintro p q ⟨x,g,l⟩ a
  have yq : A.Ensures (π.down x) q := fun _ e => a _ (A.trans e l)
  have k : B.DenseBelow x (fun t => A.le (π.down t) q) :=
    π.pullDense (D := fun s => A.le s q) yq
  obtain ⟨u,e,c⟩ := pad q
  have b : B.Ensures x u := by
    intro z l
    obtain ⟨w,j,f⟩ := k z l
    exact ⟨w,j,c w f⟩
  exact ⟨u,h.close g b,by rw [e]; exact A.refl _⟩

theorem Aligned.includes {j : X → Y} {q : Y} (a : Aligned π j q)
    (h : Saturated B G) (g : G q) {x : X} (e : π.project G x) : G (j x) := by
  obtain ⟨t,u,v⟩ := e
  obtain ⟨s,b,c,d⟩ := h.toFilter.meet g u
  exact h.close b (a _ _ c (A.trans (π.mono d) v))

#print axioms ofGeneric
#print axioms Aligned.includes
end LTF.CHOICE.Lift
