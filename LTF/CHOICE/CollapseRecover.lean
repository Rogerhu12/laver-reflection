import LTF.CHOICE.CollapseSecond
import LTF.CHOICE.CollapseRight

/-! Recovery of short histories through both factors.  The
initial segment is taken in the intermediate extension. -/
namespace LTF.CHOICE.Collapse.Factors
open LTF.G
variable {X : Type} {r : X → X → Prop} {P Q T : LTF.CHOICE.Poset r}
  {H : P.Cond → Prop} (f : Factors P Q T)
  (C : Q.Context (f.projection.project H)) (B : Base r) {d : X}

include B in
theorem firstContext (h : P.Ground H) :
    Q.Context (f.projection.project H) :=
  ⟨B.rows,B.sep,f.projectGround B.toSets h⟩

theorem secondContext (h : P.Ground H) :
    (oldOrder (C.initial B) T).Context (f.tail C B) :=
  ⟨(C.base B).rows,(C.base B).sep,f.secondGround C B h⟩

theorem recovers (ord : Ordinal r d) (dc : BelowDC r d)
    (first : ∀ i, r i d → ClosedThrough Q i)
    (second : ∀ i, r i d → ClosedThrough T i)
    (D : (oldOrder (C.initial B) T).Context (f.tail C B))
    {Y : Type} {s : Y → Y → Prop} {inc : Y → C.Universe} {a : Y}
    (S : Sets s) (I : Initial s C.mem inc)
    (cut : ∀ t, Slice s (fun z => C.mem (inc z) t)) (eq : inc a = C.check B d) :
    Recovers s D.mem (fun x => D.check (C.base B) (inc x)) a := by
  intro i mi K t m
  have l : C.mem (inc i) (C.check B d) := by
    rw [← eq]
    exact (I.edge _ _).mp mi
  exact recoverSlice D (C.base B) I S cut ((C.checkOrdinal B d ord).down l)
    (C.belowPreserved B ord dc first _ l)
    (C.secondClosure B ord dc first second _ l) m

theorem recoverCollapse {A V L : X} (reg : Regular r d) (dc : BelowDC r d)
    (left : Presents r d A L Q) (right : Presents r d V L T)
    (D : (oldOrder (C.initial B) T).Context (f.tail C B))
    {Y : Type} {s : Y → Y → Prop} {inc : Y → C.Universe} {a : Y}
    (S : Sets s) (I : Initial s C.mem inc)
    (cut : ∀ t, Slice s (fun z => C.mem (inc z) t)) (eq : inc a = C.check B d) :
    Recovers s D.mem (fun x => D.check (C.base B) (inc x)) a :=
  f.recovers C B reg.limit.1 dc
    (fun _ mi => left.closedThrough B.toSets reg mi)
    (fun _ mi => right.closedThrough B.toSets reg mi) D S I cut eq

#print axioms recoverCollapse
end LTF.CHOICE.Collapse.Factors
