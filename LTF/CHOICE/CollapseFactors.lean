import LTF.CHOICE.CollapseOld
import LTF.CHOICE.CollapsePreserve
import LTF.CHOICE.CollapseLocal

/-! The second factor stays closed after adjoining the first.
The next quotient therefore adds no short sequences of objects
of the smaller initial segment. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {inc : X → Y}
  {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop} {d : X}

theorem ClosedThrough.transfer (h : ClosedThrough P d) (I : Initial r s inc)
    (recover : ∀ i, r i d ∨ i = d → ∀ t, MapsTo s t (inc i) (inc P.base) →
      ∃ f, MapsTo r f i P.base ∧ inc f = t) : ClosedThrough (oldOrder I P) (inc d) := by
  intro u l t m desc
  have small : ∃ i, (r i d ∨ i = d) ∧ inc i = u := by
    rcases l with e|e
    · obtain ⟨i,rfl⟩ := I.down d u e
      exact ⟨i,.inl ((I.edge _ _).mpr e),rfl⟩
    exact ⟨d,.inr rfl,e.symm⟩
  obtain ⟨i,mi,rfl⟩ := small
  obtain ⟨f,n,rfl⟩ := recover i mi t m
  have dec : Descending P f := by
    intro a b x y ab e q
    exact (oldRead I).mpr (desc _ _ _ _ ((I.edge _ _).mp ab) (I.read_up e) (I.read_up q))
  obtain ⟨p,mp,low⟩ := h i mi f n dec
  refine ⟨inc p,(I.edge _ _).mp mp,?_⟩
  intro j z e
  obtain ⟨a,x,_,rfl,q⟩ := oldEntry I e
  exact I.read_up (low a x q)

theorem recoverSlice {Q : LTF.CHOICE.Poset s} {G : Q.Cond → Prop}
    (C : Q.Context G) (B : Base s) (I : Initial r s inc) (S : Sets r)
    (cut : ∀ t, Slice r (fun z => s (inc z) t)) {K : X}
    (ord : Ordinal s (inc d)) (dc : DC s (inc d)) (cl : ClosedThrough Q (inc d))
    {t : C.Universe} (m : MapsTo C.mem t (C.check B (inc d)) (C.check B (inc K))) :
    ∃ f, MapsTo r f d K ∧ C.check B (inc f) = t := by
  obtain ⟨u,n,rfl⟩ := C.noNew B ord dc cl m
  obtain ⟨f,k,rfl⟩ := mapSlice I S B.toSets (cut u) n
  exact ⟨f,k,rfl⟩

end LTF.CHOICE.Collapse

namespace LTF.CHOICE.Poset.Context
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P T : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (C : P.Context H) (B : Base r) {d K L : X}

theorem secondClosure (ord : Ordinal r d) (dc : BelowDC r d)
    (first : ∀ i, r i d → ClosedThrough P i)
    (second : ∀ i, r i d → ClosedThrough T i) :
    ∀ i, C.mem i (C.check B d) → ClosedThrough (oldOrder (C.initial B) T) i := by
  intro i mi
  obtain ⟨a,ma,rfl⟩ := (C.checkTrace B d i).mp mi
  apply (second a ma).transfer (C.initial B)
  intro j mj t m
  have l : r j d := mj.elim (ord.1 a ma j) (fun e => e.symm ▸ ma)
  exact C.noNew B (ord.down l) (dc j l) (first j l) m

theorem belowPreserved (ord : Ordinal r d) (dc : BelowDC r d)
    (cl : ∀ i, r i d → ClosedThrough P i) :
    BelowDC C.mem (C.check B d) := by
  intro i mi
  obtain ⟨a,ma,rfl⟩ := (C.checkTrace B d i).mp mi
  exact C.preserveDC B (ord.down ma) (dc a ma) (cl a ma)

theorem collapseStep (h : Presents r d K L P) (reg : Regular r d) (dc : BelowDC r d) :
    Regular C.mem (C.check B d) ∧ BelowDC C.mem (C.check B d) := by
  have cl (i) (mi : r i d) := h.closedThrough B.toSets reg mi
  exact ⟨C.preserveRegular B reg dc cl,C.belowPreserved B reg.limit.1 dc cl⟩

#print axioms secondClosure
#print axioms collapseStep
end LTF.CHOICE.Poset.Context
