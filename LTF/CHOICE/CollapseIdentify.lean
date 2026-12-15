import LTF.CHOICE.CollapseJoint
import LTF.CHOICE.CollapseRecover

/-! Exact identification of a product quotient with its two successive
quotients.  The two maps agree on canonical names, and the first
inclusion factors through the second. -/
namespace LTF.CHOICE.Collapse.Factors
open LTF.G Valuation
variable {X : Type} {r : X → X → Prop}
  {P Q T : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (f : Factors P Q T) (C : Q.Context (f.projection.project H)) (B : Base r)
  (D : (oldOrder (C.initial B) T).Context (f.tail C B)) (E : P.Context H)

def ReadsLeft (i : C.Universe → E.Universe) :=
  ∃ F, ∃ h : FilterSet Q (f.projection.project H) E.mem (E.check B) F,
    i = extend C (E.initial B) (E.base B) h

theorem identifyWith :
    ∃ (i : C.Universe → E.Universe) (j : D.Universe → E.Universe),
      Initial C.mem E.mem i ∧ Initial D.mem E.mem j ∧
      (∀ x, i (C.check B x) = E.check B x) ∧
      (∀ x, j (D.check (C.base B) x) = i x) ∧
      (∀ y, ∃ z, j z = y) ∧ f.ReadsLeft C B E i := by
  obtain ⟨F,h⟩ := E.checkedFilter B
  have a : FilterSet P H E.mem (E.check B) F := h
  obtain ⟨L,l⟩ := f.leftGraph.project (E.initial B) (E.base B).toSets a
  have left : FilterSet Q (f.projection.project H) E.mem (E.check B) L := l
  let i := extend C (E.initial B) (E.base B) left
  have I : Initial C.mem E.mem i := liftInitial C (E.initial B) (E.base B) left
  have li (x) : i (C.check B x) = E.check B x := liftCheck C B (E.initial B) (E.base B) left x
  obtain ⟨R,k⟩ := f.rightGraph.project (E.initial B) (E.base B).toSets a
  have right : FilterSet (oldOrder (C.initial B) T) (f.tail C B) E.mem i R := by
    apply (f.changeTail C B i R).mpr
    have eq : (fun x => i (C.check B x)) = E.check B := funext li
    rw [eq]
    exact k
  let j := extend D I (E.base B) right
  have J : Initial D.mem E.mem j := liftInitial D I (E.base B) right
  have lj (x) : j (D.check (C.base B) x) = i x := liftCheck D (C.base B) I (E.base B) right x
  have old (x) : j (D.check (C.base B) (C.check B x)) = E.check B x :=
    (lj _).trans (li x)
  refine ⟨i,j,I,J,li,lj,?_,L,left,rfl⟩
  apply onto B E J (D.base (C.base B)) (fun x => ⟨_,old x⟩)
  obtain ⟨G,g⟩ := f.twoFilter C B D E.gen
  refine ⟨G,?_⟩
  have eq : (fun x => j (D.check (C.base B) (C.check B x))) = E.check B := funext old
  rw [← eq]
  exact g.up J

theorem identify :
    ∃ (i : C.Universe → E.Universe) (j : D.Universe → E.Universe),
      Initial C.mem E.mem i ∧ Initial D.mem E.mem j ∧
      (∀ x, i (C.check B x) = E.check B x) ∧
      (∀ x, j (D.check (C.base B) x) = i x) ∧
      (∀ y, ∃ z, j z = y) := by
  obtain ⟨i,j,a,b,c,d,h,_⟩ := f.identifyWith C B D E
  exact ⟨i,j,a,b,c,d,h⟩

theorem recoversWith {Y : Type} {s : Y → Y → Prop} {a : Y}
    {inc : Y → C.Universe} (S : Sets s) (I : Initial s C.mem inc)
    (cut : ∀ t, Slice s (fun z => C.mem (inc z) t))
    {d A V L : X} (eq : inc a = C.check B d)
    (reg : Regular r d) (dc : BelowDC r d)
    (left : Presents r d A L Q) (right : Presents r d V L T) :
    ∃ i : C.Universe → E.Universe, Initial C.mem E.mem i ∧
      (∀ x, i (C.check B x) = E.check B x) ∧ Recovers s E.mem (fun x => i (inc x)) a ∧
      f.ReadsLeft C B E i := by
  have D := f.secondContext C B E.gen
  obtain ⟨i,j,hi,hj,li,lj,surj,reads⟩ := f.identifyWith C B D E
  have recov := f.recoverCollapse C B reg dc left right D S I cut eq
  refine ⟨i,hi,li,?_,reads⟩
  intro b mb K t m
  obtain ⟨u,rfl⟩ := surj t
  change MapsTo E.mem (j u) (i (inc b)) (i (inc K)) at m
  rw [← lj (inc b),← lj (inc K)] at m
  obtain ⟨v,h,e⟩ := recov b mb K u (mapBack hj m)
  exact ⟨v,h,(lj (inc v)).symm.trans (congrArg j e)⟩

theorem productRecovers {Y : Type} {s : Y → Y → Prop} {a : Y}
    {inc : Y → C.Universe} (S : Sets s) (I : Initial s C.mem inc)
    (cut : ∀ t, Slice s (fun z => C.mem (inc z) t))
    {d A V L : X} (eq : inc a = C.check B d)
    (reg : Regular r d) (dc : BelowDC r d)
    (left : Presents r d A L Q) (right : Presents r d V L T) :
    ∃ i : C.Universe → E.Universe, Initial C.mem E.mem i ∧
      (∀ x, i (C.check B x) = E.check B x) ∧ Recovers s E.mem (fun x => i (inc x)) a := by
  obtain ⟨i,hi,li,h,_⟩ := f.recoversWith C B E S I cut eq reg dc left right
  exact ⟨i,hi,li,h⟩

#print axioms identify
#print axioms productRecovers
end LTF.CHOICE.Collapse.Factors
