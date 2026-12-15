import LTF.CHOICE.LiftTailEmbed
import LTF.CHOICE.CollapseTransfer
import LTF.CHOICE.CollapseFactors

/-! Apply internal fusion in the intermediate model, and transport
the result through the isomorphism to the terminal extension. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {G : L.Cond → Prop} {C : P.Context (π.project G)}


open Collapse

theorem tvOfOnto {Y : Type} {s : Y → Y → Prop} {j : X → Y}
    (h : Initial r s j) (onto : ∀ y, ∃ x, j x = y) : TVMap r s j := by
  refine ⟨h.inject,h.edge,?_⟩
  rintro U _ ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := onto y
  exact ⟨x,hy⟩

theorem dcOfOnto {Y : Type} {s : Y → Y → Prop} {j : X → Y} {d : X}
    (h : Initial r s j) (onto : ∀ y, ∃ x, j x = y) (dc : DC r d) : DC s (j d) := by
  intro K A serial
  obtain ⟨k,rfl⟩ := onto K
  obtain ⟨a,rfl⟩ := onto A
  apply ((tvOfOnto h onto).branches d k a).mp
  apply dc
  intro i mi t m
  obtain ⟨y,my,e⟩ := serial _ ((h.edge _ _).mp mi) _ (oldMap h m)
  obtain ⟨x,rfl⟩ := h.down _ _ my
  exact ⟨x,(h.edge _ _).mpr my,(oldRead h).mpr e⟩

namespace Residual
variable (R : Residual π C S) {J : L.Context G} {i : C.Universe → J.Universe}
  {d : C.Universe}

theorem context (e : Stored π cut) (h : L.Ground G) : R.tail.Context R.second :=
  ⟨(C.base S).rows,(C.base S).sep,R.secondGround e h⟩

theorem recovers (e : Stored π cut) (a : Over C S J i)
    (ord : Ordinal C.mem d) (dc : BelowDC C.mem d)
    (cl : ∀ x, C.mem x d → ClosedThrough R.tail x) : Recovers C.mem J.mem i d := by
  let E := R.context e J.gen
  obtain ⟨j,h,onto,k⟩ := R.realization a E
  intro x mx K t m
  obtain ⟨u,rfl⟩ := onto t
  rw [← k x,← k K] at m
  obtain ⟨f,n,rfl⟩ := E.noNew (C.base S) (ord.down mx) (dc x mx) (cl x mx)
    (((tvOfOnto h onto).mapsAt _ _ _).mpr m)
  exact ⟨f,n,(k f).symm⟩

theorem regular (e : Stored π cut) (a : Over C S J i)
    (reg : Regular C.mem d) (dc : BelowDC C.mem d)
    (cl : ∀ x, C.mem x d → ClosedThrough R.tail x) : Regular J.mem (i d) := by
  have old := R.recovers e a reg.limit.1 dc cl
  have I := a.initial
  refine ⟨⟨initialOrdinal I _ reg.limit.1,?_,?_⟩,?_⟩
  · exact fun emp => reg.limit.2.1 (fun x m => emp _ ((I.edge _ _).mp m))
  · intro u mu
    obtain ⟨x,rfl⟩ := I.down d u mu
    obtain ⟨y,my,l⟩ := reg.limit.2.2 x ((I.edge _ _).mpr mu)
    exact ⟨_,(I.edge _ _).mp my,(I.edge _ _).mp l⟩
  intro u mu f m
  obtain ⟨x,rfl⟩ := I.down d u mu
  have mx := (I.edge _ _).mpr mu
  obtain ⟨t,n,rfl⟩ := old x mx d f m
  obtain ⟨b,mb,l⟩ := reg.bound x mx t n
  refine ⟨_,(I.edge _ _).mp mb,?_⟩
  intro v y w
  obtain ⟨p,q,_,rfl,k⟩ := oldEntry I w
  exact (I.edge _ _).mp (l p q k)

theorem below (e : Stored π cut) (a : Over C S J i)
    (ord : Ordinal C.mem d) (dc : BelowDC C.mem d)
    (cl : ∀ x, C.mem x d → ClosedThrough R.tail x) : BelowDC J.mem (i d) := by
  let E := R.context e J.gen
  obtain ⟨j,h,onto,k⟩ := R.realization a E
  intro y my
  obtain ⟨x,rfl⟩ := a.initial.down d y my
  have mx := (a.initial.edge _ _).mpr my
  rw [← k x]
  exact dcOfOnto h onto (E.preserveDC (C.base S) (ord.down mx) (dc x mx) (cl x mx))

end Residual
#print axioms Residual.recovers
#print axioms Residual.regular
#print axioms Residual.below
end LTF.CHOICE.Lift
