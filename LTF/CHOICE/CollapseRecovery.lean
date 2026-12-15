import LTF.CHOICE.CollapsePull
import LTF.CHOICE.Check

/-! A short function in the quotient with old values has an old
graph.  All simultaneous decisions are made using ground DC. -/
namespace LTF.CHOICE.Poset.Context
open LTF.G
variable {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  (C : P.Context H) (B : Base r) {d K : X}

theorem noNew (ord : Ordinal r d) (dc : Collapse.DC r d)
    (cl : Collapse.ClosedThrough P d) {f : C.Universe}
    (m : MapsTo C.mem f (C.check B d) (C.check B K)) :
    ∃ t, MapsTo r t d K ∧ C.check B t = f := by
  obtain ⟨D,dp,ho,read⟩ := Collapse.observed C (N := P.checkName B) (P.checkDef B) f
  have total : ∀ i, r i d → ∃ p : P.Cond, H p ∧ Collapse.Hit r D K i p.val := by
    intro i mi
    obtain ⟨z,e,_⟩ := m.2.1 _ (((C.initial B).edge i d).mp mi)
    obtain ⟨y,my,rfl⟩ := (C.checkTrace B K z).mp (m.2.2 _ _ e)
    obtain ⟨p,hp,q⟩ := (read i y).mp e
    exact ⟨p,hp,y,my,q⟩
  obtain ⟨p,hp,decided⟩ := dc.resolve B.toSets ord cl dp ho C.gen total
  have graph : Collapse.Formula r (fun i y => D i p.val y) := by
    intro Γ instScope i y hi hy
    exact dp hi (.param p.val) hy
  have eq : ∀ i, r i d → ∀ x y, r x K → r y K → D i p.val x → D i p.val y → x = y := by
    intro i _ x y _ _ e q
    exact C.checkInject B x y (Collapse.single m ((read i x).mpr ⟨p,hp,e⟩)
      ((read i y).mpr ⟨p,hp,q⟩))
  obtain ⟨t,n,h⟩ := B.toSets.collect graph decided eq
  refine ⟨t,n,?_⟩
  apply (LTF.CHOICE.Poset.sets C B.toSets).mapExt (Collapse.oldMap (C.initial B) n) m
  intro j z e
  obtain ⟨i,y,rfl,rfl,l⟩ := Collapse.oldEntry (C.initial B) e
  exact (read i y).mpr ⟨p,hp,((h i y).mp l).2.2⟩

theorem checkClosed (a : X) (h : Closed r a) : Closed C.mem (C.check B a) := by
  intro x mx y my
  obtain ⟨i,mi,rfl⟩ := (C.checkTrace B a x).mp mx
  obtain ⟨j,mj,rfl⟩ := (C.checkTrace B i y).mp my
  exact ((C.initial B).edge _ _).mp (h i mi j mj)

theorem checkOrdinal (a : X) (h : Ordinal r a) : Ordinal C.mem (C.check B a) := by
  refine ⟨C.checkClosed B a h.1,?_,?_⟩
  · intro x mx
    obtain ⟨i,mi,rfl⟩ := (C.checkTrace B a x).mp mx
    exact C.checkClosed B i (h.2.1 i mi)
  intro x y mx my
  obtain ⟨i,mi,rfl⟩ := (C.checkTrace B a x).mp mx
  obtain ⟨j,mj,rfl⟩ := (C.checkTrace B a y).mp my
  exact (h.2.2 i j mi mj).imp (congrArg (C.check B))
    (Or.imp ((C.initial B).edge _ _).mp ((C.initial B).edge _ _).mp)

theorem checkLimit (a : X) (h : Limit r a) : Limit C.mem (C.check B a) := by
  refine ⟨C.checkOrdinal B a h.1,?_,?_⟩
  · exact fun empty => h.2.1 (fun i mi => empty _ (((C.initial B).edge _ _).mp mi))
  intro x mx
  obtain ⟨i,mi,rfl⟩ := (C.checkTrace B a x).mp mx
  obtain ⟨j,mj,l⟩ := h.2.2 i mi
  exact ⟨_,((C.initial B).edge _ _).mp mj,((C.initial B).edge _ _).mp l⟩

theorem preserveRegular (reg : Collapse.Regular r d)
    (dc : ∀ a, r a d → Collapse.DC r a)
    (cl : ∀ a, r a d → Collapse.ClosedThrough P a) :
    Collapse.Regular C.mem (C.check B d) := by
  refine ⟨C.checkLimit B d reg.limit,?_⟩
  intro a ma f m
  obtain ⟨i,mi,rfl⟩ := (C.checkTrace B d a).mp ma
  obtain ⟨g,n,rfl⟩ := C.noNew B (reg.limit.1.down mi) (dc i mi) (cl i mi) m
  obtain ⟨b,mb,h⟩ := reg.bound i mi g n
  refine ⟨C.check B b,((C.initial B).edge _ _).mp mb,?_⟩
  intro j x e
  obtain ⟨k,y,_,rfl,q⟩ := Collapse.oldEntry (C.initial B) e
  exact ((C.initial B).edge _ _).mp (h k y q)

#print axioms noNew
#print axioms preserveRegular
end LTF.CHOICE.Poset.Context
