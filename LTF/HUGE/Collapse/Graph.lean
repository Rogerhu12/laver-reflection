import LTF.HUGE.Collapse.Kit

/-! Bounded comprehension of relations and actual function graphs.
Given a relation total on a set into a set, the selecting graph below
is obtained by applying object choice to its nonempty sections. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

theorem key (m : MapsTo r f a b) (e : Reads r f x y) : r x a := by
  obtain ⟨p,g,h⟩ := e
  obtain ⟨u,v,k,l⟩ := m.1 p g
  obtain ⟨rfl,rfl⟩ := op_unique h l
  exact k

theorem value (m : MapsTo r f a b) (e : Reads r f x y) : r y b := m.2.2 _ _ e

theorem unique (m : MapsTo r f a b) (e : Reads r f x y) (g : Reads r f x z) : y = z := by
  obtain ⟨_,_,h⟩ := m.2.1 _ (key m e)
  exact (h _ e).trans (h _ g).symm

theorem read (m : MapsTo r f a b) (e : r x a) :
    ∃ y, Reads r f x y ∧ r y b := by
  obtain ⟨y,g,_⟩ := m.2.1 x e
  exact ⟨y,g,value m g⟩

def Section (r : X → X → Prop) (R : X → X → Prop) (b x S : X) :=
  ∀ y, r y S ↔ r y b ∧ R x y

variable {R : X → X → Prop}

theorem D2.sectionDef (p : D2 r R) (b : X) : D2 r (Section r R b) := by
  intro Γ sc f g x y
  unfold Section
  apply TypedPure.all
  exact .iff' (.mem .top (.wk y)) (.both (.mem .top (par b)) (p (.wk x) .top))

namespace Kit
variable (Z : Kit r)
include Z

theorem graph (a b : X) (p : D2 r R) (out : ∀ x y, r x a → R x y → r y b) :
    ∃ f, (∀ u, r u f → ∃ x y, r x a ∧ OP r x y u) ∧
      ∀ x y, Reads r f x y ↔ r x a ∧ R x y := by
  obtain ⟨d,h⟩ := Z.product a b
  have dp : D1 r (Scan r R) := by
    intro Γ sc f w
    unfold Scan
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (p (.wk .top) .top) (.op (.wk .top) .top (.wk (.wk w)))
  obtain ⟨q,k⟩ := Z.cut d dp
  refine ⟨q,?_,fun x y => ⟨?_,?_⟩⟩
  · intro u hu
    obtain ⟨x,y,i,_,j⟩ := (h u).mp ((k u).mp hu).1
    exact ⟨x,y,i,j⟩
  · rintro ⟨u,hu,op⟩
    obtain ⟨m,s,t,n,e⟩ := (k u).mp hu
    obtain ⟨rfl,rfl⟩ := op_unique e op
    obtain ⟨a',b',i,_,j⟩ := (h u).mp m
    obtain ⟨rfl,rfl⟩ := op_unique j e
    exact ⟨i,n⟩
  · rintro ⟨m,n⟩
    obtain ⟨u,e⟩ := Z.op x y
    exact ⟨u,(k u).mpr ⟨(h u).mpr ⟨x,y,m,out x y m n,e⟩,x,y,n,e⟩,e⟩

theorem build (a b : X) (p : D2 r R) (out : ∀ x y, r x a → R x y → r y b)
    (fn : FunctionalOn r R a) : ∃ f, MapsTo r f a b ∧ ∀ x y, Reads r f x y ↔ r x a ∧ R x y := by
  obtain ⟨f,h,t⟩ := Z.graph a b p out
  refine ⟨f,⟨h,?_,?_⟩,t⟩
  · intro x m
    obtain ⟨y,g,u⟩ := fn x m
    exact ⟨y,(t _ _).mpr ⟨m,g⟩,fun z e => u z ((t _ _).mp e).2⟩
  · intro x y e
    obtain ⟨i,j⟩ := (t _ _).mp e
    exact out _ _ i j

theorem mapEq {g : X} (m : MapsTo r f a b) (n : MapsTo r g a c)
    (eq : ∀ x y z, Reads r f x y → Reads r g x z → y = z) : f = g := by
  apply Z.ext
  intro u
  constructor
  · intro h
    obtain ⟨x,y,j,k⟩ := m.1 u h
    obtain ⟨z,w,_⟩ := read n j
    have e := eq x y z ⟨u,h,k⟩ w
    subst z
    obtain ⟨v,s,t⟩ := w
    exact Z.opEq t k ▸ s
  · intro h
    obtain ⟨x,y,j,k⟩ := n.1 u h
    obtain ⟨z,w,_⟩ := read m j
    have e := eq x z y w ⟨u,h,k⟩
    subst z
    obtain ⟨v,s,t⟩ := w
    exact Z.opEq t k ▸ s

theorem select (a b : X) (p : D2 r R) (tot : ∀ x, r x a → ∃ y, r y b ∧ R x y) :
    ∃ f, MapsTo r f a b ∧ ∀ x y, Reads r f x y → R x y := by
  obtain ⟨c,h⟩ := Z.power b
  have ne : D1 r (fun s => ∃ y, r y s) := by
    intro Γ sc f v
    apply TypedPure.ex
    exact .mem .top (.wk v)
  obtain ⟨d,j⟩ := Z.cut c (P := fun s => ∃ y, r y s) (fun v => ne v)
  obtain ⟨g,k,l⟩ := Z.choice d (fun s m => ((j s).mp m).2)
  let Q := fun x y => ∃ s, Section r R b x s ∧ Reads r g s y
  have pureQ : D2 r Q := by
    intro Γ sc x y u v
    unfold Q
    apply TypedPure.ex
    exact .both (p.sectionDef b (.wk u) .top) (.reads (par g) .top (.wk v))
  have sections : ∀ x, r x a → ∀ s, Section r R b x s → r s d := by
    intro x m s n
    obtain ⟨y,i,t⟩ := tot x m
    exact (j _).mpr ⟨(h _).mpr (fun z e => ((n z).mp e).1),y,(n y).mpr ⟨i,t⟩⟩
  have good : ∀ x y, r x a → Q x y → r y b ∧ R x y := by
    rintro x y m ⟨s,n,e⟩
    exact (n y).mp (l s (sections x m s n) y e)
  have fn : FunctionalOn r Q a := by
    intro x m
    obtain ⟨s,n⟩ := Z.cut b (p.left x)
    obtain ⟨y,w,u⟩ := k s (sections x m s n)
    refine ⟨y,⟨s,n,w⟩,?_⟩
    rintro z ⟨t,o,e⟩
    have i : t = s := Z.ext (fun v => (o v).trans (n v).symm)
    subst t
    exact u _ e
  obtain ⟨f,m,n⟩ := Z.build a b pureQ (fun x y i t => (good _ _ i t).1) fn
  exact ⟨f,m,fun x y e => (good _ _ (key m e) ((n x y).mp e).2).2⟩

theorem collect (a : X) (p : D2 r R) (tot : ∀ x, r x a → ∃ y, R x y) :
    ∃ b f, MapsTo r f a b ∧ ∀ x y, Reads r f x y → R x y := by
  obtain ⟨b,t⟩ := Z.B.collect R p a
  exact ⟨b,Z.select a b p (fun x h => t x h (tot x h))⟩

end Kit
#print axioms Kit.select
#print axioms Kit.collect
end LTF.HUGE.Standard.Collapse
