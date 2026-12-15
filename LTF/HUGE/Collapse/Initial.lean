import LTF.HUGE.Collapse.Trace

/-! Normality makes the trace on the first cardinal an initial segment.
The point k itself belongs to the next trace almost everywhere, so the
initial segment has length strictly less than k. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

def Cut (r : X → X → Prop) (k x d : X) := ∀ i, r i d ↔ r i x ∧ r i k

def Drops (r : X → X → Prop) (U k : X) :=
  Large r U (fun x => ∃ d, r d k ∧ Cut r k x d)

theorem cutDef : D2 r (Cut r k) := by
  intro Γ sc x d a b
  unfold Cut
  apply TypedPure.all
  exact .iff' (.mem .top (.wk b)) (.both (.mem .top (.wk a)) (.mem .top (par k)))

theorem Cut.eq (p : Cut r k x a) (q : Cut r k x b) (Z : Kit r) : a = b :=
  Z.ext (fun i => (p i).trans (q i).symm)

theorem Cut.ord (p : Cut r k x d) (h : Ordinal r k)
    (s : ∀ i, r i x → r i k → Sub r i x) : Ordinal r d := by
  have m : Sub r d k := fun i w => ((p i).mp w).2
  refine ⟨?_,fun i w => h.2.1 _ (m i w),fun i j u v => h.2.2 _ _ (m i u) (m j v)⟩
  intro i w j l
  obtain ⟨a,b⟩ := (p i).mp w
  exact (p j).mpr ⟨s i a b j l,h.1 i b j l⟩

theorem Cut.identity (p : Cut r k x d) (Z : Kit r) (h : Ordinal r k) (g : Ordinal r d) :
    ∃ f, Curve r x k d f ∧ ∀ i, r i d → Reads r f i i := by
  have q : D2 r (fun i y => i = y) := fun v w => .eq v w
  obtain ⟨f,m,n⟩ := Z.build d d (R := fun i y => i = y) q (by rintro i y t rfl; exact t)
    (fun i _ => ⟨i,rfl,fun _ e => e.symm⟩)
  have fix : ∀ i, r i d → Reads r f i i := fun i t => (n i i).mpr ⟨t,rfl⟩
  refine ⟨f,⟨g,h,m.2.1,fun i _ y e => (p y).mp (value m e),?_,?_⟩,fix⟩
  · intro i a b
    have c := (p i).mpr ⟨a,b⟩
    exact ⟨i,c,fix i c⟩
  · intro i _ j _ u v a b
    have s := ((n _ _).mp a).2
    have t := ((n _ _).mp b).2
    subst u v
    exact Iff.rfl

theorem Curve.fixed (C : Curve r x t a f) (Z : Kit r)
    (kk : Ordinal r k) (kt : r k t) (kx : r k x) (p : Cut r k x d) (l : r d k) :
    r d a ∧ Reads r f d k ∧ ∀ i, r i d → Reads r f i i := by
  obtain ⟨g,D,h⟩ := p.identity Z kk (kk.down l)
  obtain ⟨u,v⟩ := C.hit Z kx kt D
  refine ⟨u,v,?_⟩
  intro i b
  obtain ⟨z,m,_⟩ := (C.lower u v).total i b
  have e := (C.lower u v).agree Z D i b b z i m (h i b)
  exact e ▸ m

namespace Seed
variable (S : Seed r I U k t)
include S

theorem drops (q : Ordinal r b) (l : r k b) (p : Large r U (fun x => TraceType r x b k)) :
    Drops r U k := by
  apply ((S.closed.both (S.point S.low) S.F).both p S.F).mono
  rintro x ⟨⟨h,m⟩,n⟩
  obtain ⟨d,s⟩ := S.Z.cut x (P := fun i => r i k) (fun v => .mem v (par k))
  have e : Cut r k x d := s
  obtain ⟨g,D,_⟩ := e.identity S.Z S.kord (e.ord S.kord h)
  obtain ⟨f,C⟩ := curve S.kord q n
  exact ⟨d,(C.hit S.Z m l D).1,e⟩

theorem above (p : Drops r U k) (l : r i k) :
    Large r U (fun x => ∃ d, r d k ∧ Cut r k x d ∧ r i d) := by
  apply (Large.both p (S.point (S.top.1 k S.low i l)) S.F).mono
  rintro x ⟨⟨d,m,n⟩,h⟩
  exact ⟨d,m,n,(n i).mpr ⟨h,l⟩⟩

end Seed
#print axioms Seed.drops
#print axioms Curve.fixed
end LTF.HUGE.Standard.Collapse
