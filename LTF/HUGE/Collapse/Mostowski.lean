import LTF.HUGE.Collapse.Enumeration

/-! Internal Mostowski collapse of the restriction of membership to
a set M inside a transitive set W. The recursive function is an actual
object. Its values outside M are immaterial. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

open LTF.CHOICE.Recursion
variable {M W : X}

def ExtensionalOn (r : X → X → Prop) (M : X) :=
  ∀ y, r y M → ∀ z, r z M → (∀ i, r i M → (r i y ↔ r i z)) → y = z

def Image (r : X → X → Prop) (M x f y : X) :=
  ∀ w, r w y ↔ ∃ u, r u x ∧ r u M ∧ Reads r f u w

theorem Kit.rangeBound (Z : Kit r) (f : X) :
    ∃ b, ∀ i y, Reads r f i y → r y b := by
  obtain ⟨a,h⟩ := Z.union f
  obtain ⟨b,k⟩ := Z.union a
  refine ⟨b,?_⟩
  rintro i y ⟨p,m,u,v,_,dv,dp⟩
  have l := (h v).mpr ⟨p,m,(dp v).mpr (.inr rfl)⟩
  exact (k y).mpr ⟨v,l,(dv y).mpr (.inr rfl)⟩

theorem Kit.imageRule (Z : Kit r) (M : X) : Rule r (Image r M) where
  pure := by
    intro Γ sc x f y i j k
    unfold Image
    apply TypedPure.all
    apply TypedPure.iff' (.mem .top (.wk k))
    apply TypedPure.ex
    exact .both (.mem .top (.wk (.wk i)))
      (.both (.mem .top (par M)) (.reads (.wk (.wk j)) .top (.wk .top)))
  localEq := by
    intro x f g y h m w
    exact (m w).trans (exists_congr fun i => and_congr_right fun l =>
      and_congr Iff.rfl (h i l w))
  single := fun {x f y z} h m => Z.ext (fun w => (h w).trans (m w).symm)
  total := by
    intro x f _
    obtain ⟨b,h⟩ := Z.rangeBound f
    let Q := fun w => ∃ u, r u x ∧ r u M ∧ Reads r f u w
    have q : D1 r Q := by
      intro Γ sc w v
      unfold Q
      apply TypedPure.ex
      exact .both (.mem .top (par x)) (.both (.mem .top (par M))
        (.reads (par f) .top (.wk v)))
    obtain ⟨y,k⟩ := Z.cut b q
    refine ⟨y,fun w => (k w).trans ⟨And.right,?_⟩⟩
    rintro ⟨u,a,d,e⟩
    exact ⟨h u w e,u,a,d,e⟩

structure Mostowski (r : X → X → Prop) (M f : X) : Prop where
  Z : Kit r
  ext : ExtensionalOn r M
  total : FunctionalOn r (Reads r f) M
  law : ∀ x, r x M → ∀ y, Reads r f x y → Image r M x f y

theorem Kit.mostowski (Z : Kit r) (u : Sub r M W) (cl : Closed r W) (h : ExtensionalOn r M) :
    ∃ f, Mostowski r M f := by
  obtain ⟨b,f,m,e⟩ := Z.run (Z.imageRule M) cl
  exact ⟨f,Z,h,fun x l => m.2.1 x (u x l),fun x _ => e x⟩

namespace Mostowski
variable (C : Mostowski r M f)
include C

theorem same (m : r x M) (p : Reads r f x y) (q : Reads r f x z) : y = z := by
  obtain ⟨_,_,h⟩ := C.total _ m
  exact (h _ p).trans (h _ q).symm

theorem injective : ∀ a, r a M → ∀ b y, r b M → Reads r f a y → Reads r f b y → a = b := by
  let P := fun a => ∀ b y, r b M → Reads r f a y → Reads r f b y → a = b
  have p : D1 r P := by
    intro Γ sc a v
    unfold P
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (.mem (.wk .top) (par M))
      (.imp (.reads (par f) (.wk (.wk v)) .top)
        (.imp (.reads (par f) (.wk .top) .top) (.eq (.wk (.wk v)) (.wk .top))))
  apply C.Z.inductionOn M p
  intro a m ih b y n u v
  apply C.ext a m b n
  intro i h
  obtain ⟨z,w,_⟩ := C.total i h
  constructor
  · intro l
    obtain ⟨j,e,g,q⟩ := (C.law b n y v z).mp ((C.law a m y u z).mpr ⟨i,l,h,w⟩)
    have eq := ih i l h j z g w q
    exact eq.symm ▸ e
  intro l
  obtain ⟨j,e,g,q⟩ := (C.law a m y u z).mp ((C.law b n y v z).mpr ⟨i,l,h,w⟩)
  have eq := ih j e g i z h q w
  exact eq ▸ e

theorem edge (m : r a M) (n : r b M) (u : Reads r f a y) (v : Reads r f b z) :
    r a b ↔ r y z := by
  refine ⟨fun w => (C.law b n z v y).mpr ⟨a,w,m,u⟩,?_⟩
  intro w
  obtain ⟨i,j,l,g⟩ := (C.law b n z v y).mp w
  exact C.injective i l a y m g u ▸ j

end Mostowski
#print axioms Kit.mostowski
#print axioms Mostowski.edge
end LTF.HUGE.Standard.Collapse
