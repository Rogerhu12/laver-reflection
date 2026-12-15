import LTF.CHOICE.CollapseFrameEnd
import LTF.CHOICE.TapeColumns

/-! A column covers each individual old set of rank below its target.
Transport the injection through any realization of the successor step. -/
namespace LTF.CHOICE.Lift.Iteration.Segment.Frame
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s d : X}
  {B : Segment D A levels f t L} {N : Network P} {G : L.Cond → Prop}
  (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  (S : Base r) (J : L.Context G)

def CoversStage (b c : Sites r D.tail) (v k : X) :=
  ∀ U, (F.atContext limits S J b).mem U
      (((F.atContext limits S J b).base S).stage ((F.atContext limits S J b).check S k)) →
    ∃ W g, F.atInc limits S J c W = F.atInc limits S J b U ∧
      Injects (F.atContext limits S J c).mem g W ((F.atContext limits S J c).check S v)

theorem coversStage {b c : Sites r D.tail} {v k : X}
    {R : LTF.CHOICE.Poset (F.atContext limits S J b).mem} {H : R.Cond → Prop}
    {K L' : (F.atContext limits S J b).Universe}
    (E : R.Context H) {j : E.Universe → (F.atContext limits S J c).Universe}
    (I : Initial E.mem (F.atContext limits S J c).mem j)
    (comm : ∀ x, F.atInc limits S J c (j (E.check ((F.atContext limits S J b).base S) x)) =
      F.atInc limits S J b x)
    (ord : Ordinal r k)
    (reg : Regular (F.atContext limits S J b).mem ((F.atContext limits S J b).check S v))
    (p : Presents (F.atContext limits S J b).mem ((F.atContext limits S J b).check S v) K L' R)
    (keys : Product (F.atContext limits S J b).mem ((F.atContext limits S J b).check S v)
      ((F.atContext limits S J b).check S k) K)
    (cols : ColumnValues ((F.atContext limits S J b).base S)
      ((F.atContext limits S J b).check S v) ((F.atContext limits S J b).check S k) L') :
    F.CoversStage limits S J b c v k := by
  let C := F.atContext limits S J b
  let A := C.base S
  have o := C.checkOrdinal S k ord
  have eq : j (E.check A (C.check S v)) = (F.atContext limits S J c).check S v := by
    apply (F.atIncSpec limits S J c).initial.inject
    exact (comm _).trans (((F.atIncSpec limits S J b).check v).trans
      ((F.atIncSpec limits S J c).check v).symm)
  intro U m
  have mk := (A.memStage o U).mp m
  have col : Columns E.mem (E.check A (C.check S v)) (E.check A U) := by
    apply E.collapsedColumn A p reg keys mk
    intro y my i a mi q
    apply (cols _ mk i a mi q y).mpr
    exact (A.powerStage (A.rankOrd U) y).mpr
      ((A.stageClosed (A.rankOrd U)) _ ((A.memStage (A.rankOrd U) _).mpr (A.rankMem my)))
  obtain ⟨g,m⟩ := col.injects (E.base A).toSets (E.checkOrdinal A _ reg.limit.1)
  refine ⟨_,j g,comm U,?_⟩
  rw [← eq]
  exact injectUp I m

#print axioms coversStage
end LTF.CHOICE.Lift.Iteration.Segment.Frame
