import LTF.CHOICE.LiftReplace

/-! The actual ground order has a stored projection to the old
forcing, and padding by the empty tail is a complete embedding. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {A : Parameters X}
  {tail levels direct d k l n : X}

namespace Stock

variable {x y z : X}

namespace Family
variable (F : Family D tail direct f a)

theorem storedHead :
    ∃ cut, ∀ x : Point r a, ∀ y, Reads r cut x.val y ↔ (F.head x).val = y := by
  have dp : Formula r (fun x y => Ladder.Extra r y tail x) := by
    intro Δ instScope x y hx hy
    exact extraFormula r tail hy hx
  obtain ⟨u,_,m⟩ := F.sets.pack (P := fun x y => Ladder.Extra r y tail x) dp a P.base
  refine ⟨u,?_⟩
  intro x y
  rw [m,and_iff_right x.property]
  constructor
  · rintro ⟨l,e⟩
    exact congrArg Subtype.val (F.unique x ⟨y,l⟩ e)
  rintro rfl
  exact ⟨(F.head x).property,F.extra x⟩

theorem pad (l : ∀ b, r b direct → ∃ u, r u b) (p : P.Cond) :
    ∃ x : Point r a, x.val = p.val ∧ F.head x = p ∧
      ∀ y, P.order.le (F.head y) p → F.Le y x := by
  have e : Ladder.Extra r p.val tail p.val :=
    ⟨fun _ h => h,fun _ h => .inl h,
      fun i k n _ h _ => (F.apart p i k n h).elim⟩
  have h : Candidate P tail direct f p.val := by
    refine ⟨⟨p.val,p.property,e⟩,?_,fun i n k m => (F.apart p i k n m).elim⟩
    intro b m
    obtain ⟨u,k⟩ := l b m
    exact ⟨u,k,fun i _ t n g => (F.apart p i t n g).elim⟩
  let x : Point r a := ⟨p.val,(F.carrier p.val).mpr h⟩
  have eq := F.unique x p e
  refine ⟨x,rfl,eq,?_⟩
  intro y b
  refine ⟨by rwa [eq],?_⟩
  intro i H C m n k
  exact (F.apart p _ i.property n k).elim

variable (g : X) (k : ∀ x y : Point r a, Reads r g x.val y.val ↔ F.Le x y)
  (h : F.Earlier)

noncomputable def projection : Projection P.order (F.ordered g k h).order where
  down := F.head
  splice := F.replace
  mono := fun {x y} l => ((k x y).mp l).1
  cut := fun {x p} _ => (F.replaced x p).1
  strengthen := fun {x p} l => (k _ _).mpr (F.stronger l)
  glb := fun {x y p} _ m l => (k _ _).mpr (F.greatest ((k y x).mp m) l)

theorem extension (w : Rich r) (d : F.Earlier) (l : ∀ b, r b direct → ∃ u, r u b) :
    ∃ (L : Poset r) (π : Projection P.order L.order) (cut : X), L.base = a ∧
      Stored π cut ∧ π.Padding ∧
      (∀ x : L.Cond, Ladder.Extra r (π.down x).val tail x.val) ∧
      (∀ (x : L.Cond) p i, r i tail → ∀ n, Reads r (π.splice x p).val i n ↔ Reads r x.val i n) ∧
      ∀ p : P.Cond, ∃ x : L.Cond, x.val = p.val ∧ π.down x = p := by
  obtain ⟨g',m⟩ := F.graph w
  obtain ⟨cut,b⟩ := F.storedHead
  refine ⟨F.ordered g' m d,F.projection g' m d,cut,rfl,b,?_,F.extra,
    fun x p => (F.replaced x p).2,?_⟩
  · intro p
    obtain ⟨x,_,e,j⟩ := F.pad l p
    exact ⟨x,e,fun t k => (m t x).mpr (j t k)⟩
  intro p
  obtain ⟨x,e,j,_⟩ := F.pad l p
  exact ⟨x,e,j⟩

end Family
end Stock
#print axioms Stock.Family.extension
end LTF.CHOICE.Lift
