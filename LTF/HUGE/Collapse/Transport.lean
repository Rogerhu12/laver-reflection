import LTF.HUGE.Collapse.Inverse

/-! Transport of internal assignments in both directions. An assignment
on the target can be pulled back as soon as all its entries lie in M. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {n V M W s s' t' : X}

def Correspond (r : X → X → Prop) (e s t : X) :=
  ∀ i x y, Reads r s i x → Reads r t i y → Reads r e x y

theorem corrDef : D2 r (Correspond r e) := by
  intro Γ sc s t i j
  unfold Correspond
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (.reads (.wk (.wk (.wk i))) (.wk (.wk .top)) (.wk .top))
    (.imp (.reads (.wk (.wk (.wk j))) (.wk (.wk .top)) .top)
      (.reads (par e) (.wk .top) .top))

namespace Inverse
variable (E : Inverse r e V M W)
include E

theorem wide (p : MapsTo r t n M) : MapsTo r t n W :=
  ⟨p.1,p.2.1,fun _ y h => E.sub y (value p h)⟩

theorem forward (p : MapsTo r s n V) : ∃ t, MapsTo r t n M ∧ Correspond r e s t := by
  let R := fun i y => ∃ x, Reads r s i x ∧ Reads r e x y
  have d : D2 r R := by
    intro Γ sc i y u v
    unfold R
    apply TypedPure.ex
    exact .both (.reads (par s) (.wk u) .top) (.reads (par e) .top (.wk v))
  have total : ∀ i, r i n → ∃ y, r y M ∧ R i y := by
    intro i l
    obtain ⟨x,u,v⟩ := read p l
    obtain ⟨y,w,j⟩ := read E.onto.1 v
    exact ⟨y,j,x,u,w⟩
  obtain ⟨t,m,g⟩ := E.Z.select n M d total
  refine ⟨t,m,?_⟩
  intro i x y h j
  obtain ⟨z,u,v⟩ := g i y j
  exact unique p u h ▸ v

theorem backward (p : MapsTo r t n M) : ∃ s, MapsTo r s n V ∧ Correspond r e s t := by
  let R := fun i x => ∃ y, Reads r t i y ∧ Reads r e x y
  have d : D2 r R := by
    intro Γ sc i x u v
    unfold R
    apply TypedPure.ex
    exact .both (.reads (par t) (.wk u) .top) (.reads (par e) (.wk v) .top)
  have total : ∀ i, r i n → ∃ x, r x V ∧ R i x := by
    intro i l
    obtain ⟨y,u,v⟩ := read p l
    obtain ⟨x,j,w⟩ := E.onto.2 y v
    exact ⟨x,j,y,u,w⟩
  obtain ⟨s,m,g⟩ := E.Z.select n V d total
  refine ⟨s,m,?_⟩
  intro i x y h j
  obtain ⟨z,u,v⟩ := g i x h
  exact unique p u j ▸ v

theorem offUp (p : MapsTo r s n V) (q : MapsTo r t n M) (q' : MapsTo r t' n M)
    (c : Correspond r e s t) (c' : Correspond r e s' t')
    (h : TOP2.AgreesOff r i s s') : TOP2.AgreesOff r i t t' := by
  rintro j y ⟨l,w⟩
  have jn := key q w
  obtain ⟨x,v,_⟩ := read p jn
  obtain ⟨z,m,_⟩ := read q' jn
  have eq := unique E.onto.1 (c' j x z (h j x ⟨l,v⟩) m) (c j x y v w)
  exact eq ▸ m

theorem offDown (p : MapsTo r s n V) (q : MapsTo r t n M) (p' : MapsTo r s' n V)
    (c : Correspond r e s t) (c' : Correspond r e s' t')
    (h : TOP2.AgreesOff r i t t') : TOP2.AgreesOff r i s s' := by
  rintro j x ⟨l,w⟩
  have jn := key p w
  obtain ⟨y,v,_⟩ := read q jn
  obtain ⟨z,m,_⟩ := read p' jn
  have eq := E.inj z x y (c' j z y m (h j y ⟨l,v⟩)) (c j x y w v)
  exact eq ▸ m

end Inverse

theorem Correspond.atom (c : Correspond r e s t)
    (p : MapsTo r s n V) (q : MapsTo r t n M) (l : r i n) (m : r j n)
    {R : X → X → Prop} (h : ∀ x y a b, Reads r e x a → Reads r e y b → (R x y ↔ R a b)) :
    (∃ x y, Reads r s i x ∧ Reads r s j y ∧ R x y) ↔
      ∃ a b, Reads r t i a ∧ Reads r t j b ∧ R a b := by
  constructor
  · rintro ⟨x,y,u,v,w⟩
    obtain ⟨a,ta,_⟩ := read q l
    obtain ⟨b,tb,_⟩ := read q m
    exact ⟨a,b,ta,tb,(h x y a b (c i x a u ta) (c j y b v tb)).mp w⟩
  rintro ⟨a,b,u,v,w⟩
  obtain ⟨x,sx,_⟩ := read p l
  obtain ⟨y,sy,_⟩ := read p m
  exact ⟨x,y,sx,sy,(h x y a b (c i x a sx u) (c j y b sy v)).mpr w⟩

#print axioms Inverse.backward
#print axioms Correspond.atom
end LTF.HUGE.Standard.Collapse
