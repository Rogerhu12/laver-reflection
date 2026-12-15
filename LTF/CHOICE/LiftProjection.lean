import LTF.CHOICE.LiftOrder

/-! Prefix replacement is the strongest common information supplied
by an old condition and a stronger prefix. The arguments use this
property up to the forcing preorder. -/
namespace LTF.CHOICE.Lift
variable {X Y Z : Type} {A : Order X} {B : Order Y} {C : Order Z}

structure Projection (A : Order X) (B : Order Y) where
  down : Y → X
  splice : Y → X → Y
  mono : ∀ {p q}, B.le p q → A.le (down p) (down q)
  cut : ∀ {p s}, A.le s (down p) → down (splice p s) = s
  strengthen : ∀ {p s}, A.le s (down p) → B.le (splice p s) p
  glb : ∀ {p t s}, A.le s (down p) → B.le t p → A.le (down t) s →
    B.le t (splice p s)

namespace Projection
variable (π : Projection A B) {p q r : Y} {s t : X} {H : X → Prop}

theorem refineSplice (u : A.le s (π.down p)) (l : A.le t s) :
    B.le (π.splice p t) (π.splice p s) := by
  have d := A.trans l u
  apply π.glb u (π.strengthen d)
  rw [π.cut d]
  exact l

theorem modify (a : B.le p q) (l : A.le s (π.down p)) :
    B.le (π.splice p s) (π.splice q s) := by
  apply π.glb (A.trans l (π.mono a)) (B.trans (π.strengthen l) a)
  rw [π.cut l]
  exact A.refl _

theorem pullDense {D : X → Prop} (a : A.DenseBelow (π.down p) D) :
    B.DenseBelow p (fun q => D (π.down q)) := by
  intro q l
  obtain ⟨s,d,m⟩ := a _ (π.mono l)
  exact ⟨_,π.strengthen d,by change D (π.down (π.splice q s)); rw [π.cut d]; exact m⟩

/-- The existential witness lives in the base filter. -/
def Quot (H : X → Prop) (p q : Y) :=
  ∃ s, H s ∧ A.le s (π.down p) ∧ A.le s (π.down q) ∧ B.le (π.splice p s) q

theorem quotOfLe (hp : H (π.down p)) (h : B.le p q) : π.Quot H p q :=
  ⟨_,hp,A.refl _,π.mono h,B.trans (π.strengthen (A.refl _)) h⟩

theorem quotSource (h : Filter A H) (a : π.Quot H p q) : H (π.down p) := by
  obtain ⟨s,m,l,_⟩ := a
  exact h.up l m

theorem quotTarget (h : Filter A H) (a : π.Quot H p q) : H (π.down q) := by
  obtain ⟨s,m,_,l,_⟩ := a
  exact h.up l m

theorem quotTrans (h : Filter A H) (a : π.Quot H p q) (b : π.Quot H q r) :
    π.Quot H p r := by
  obtain ⟨s,i,l,_,u⟩ := a
  obtain ⟨t,j,m,n,v⟩ := b
  obtain ⟨d,w,x,y⟩ := h.meet i j
  refine ⟨d,w,A.trans x l,A.trans y n,B.trans (π.glb m ?_ ?_) v⟩
  · exact B.trans (π.refineSplice l x) u
  rw [π.cut (A.trans x l)]
  exact y

theorem quotCompatible (h : Filter A H) :
    (∃ r, π.Quot H r p ∧ π.Quot H r q) ↔
    ∃ r, H (π.down r) ∧ B.le r p ∧ B.le r q := by
  constructor
  · rintro ⟨r,⟨s,i,l,_,u⟩,⟨t,j,m,_,v⟩⟩
    obtain ⟨d,w,x,y⟩ := h.meet i j
    refine ⟨π.splice r d,?_,B.trans (π.refineSplice l x) u,
      B.trans (π.refineSplice m y) v⟩
    rw [π.cut (A.trans x l)]
    exact w
  rintro ⟨r,u,v,w⟩
  exact ⟨r,π.quotOfLe u v,π.quotOfLe u w⟩

def quotient (h : Filter A H) : Order {p : Y // H (π.down p)} where
  le p q := π.Quot H p.val q.val
  refl p := π.quotOfLe p.property (B.refl _)
  trans := fun a b => π.quotTrans h a b

theorem equivalentSplice (m : H s) (l : A.le s (π.down p)) :
    π.Quot H p (π.splice p s) ∧ π.Quot H (π.splice p s) p := by
  have e := π.cut l
  refine ⟨⟨s,m,l,?_,B.refl _⟩,π.quotOfLe ?_ (π.strengthen l)⟩
  · rw [e]
    exact A.refl _
  rw [e]
  exact m

end Projection

/-- A condition forces all images of members of the projected filter
into the upper filter. The formulation uses only dense strengthenings. -/
def Aligned (π : Projection A B) (j : X → Y) (q : Y) :=
  ∀ t x, B.le t q → A.le (π.down t) x → B.Ensures t (j x)

theorem alignedOfFixed (π : Projection A B) (j : X → Y)
    (fixed : ∀ p, B.le p (j (π.down p)))
    (mono : ∀ {x y}, A.le x y → B.le (j x) (j y)) (q : Y) : Aligned π j q :=
  fun t _ _ l => Order.ensuresOfLe (B.trans (fixed t) (mono l))

#print axioms Projection.quotCompatible
#print axioms alignedOfFixed
end LTF.CHOICE.Lift
