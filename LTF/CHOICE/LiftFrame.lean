import LTF.CHOICE.LiftView

/-! Reading the intermediate forcings from the history. A projection
to the base uses the very same graph at every intermediate cut. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

variable {D : Policy P} {A : Parameters X} {levels tail direct : X}
  {L Q : Poset r}

namespace Segment
variable (B : Segment D A levels f t L)

structure Frame (B : Segment D A levels f t L) (N : Network P) (s : X)
    extends Stock.Family N D.tail D.direct s L.base where
  view : B.View N s
  ord : Ordinal r t
  all : ∀ i, r i D.tail → r i t
  reports : ∀ (i : Sites r D.tail), Reports r f i.val (side i)
  rest : ∀ (i : Sites r D.tail), Segment D A levels f i.val (side i)

variable {B} {N : Network P} {s : X}

theorem View.frame (v : B.View N s) (ord : Ordinal r t) (below : ∀ i, r i D.tail → r i t) :
    Nonempty (B.Frame N s) := by
  have prev (i : Sites r D.tail) := B.prev _ (below _ i.property)
  let Q := fun i : Sites r D.tail => Classical.choose (prev i)
  have e (i : Sites r D.tail) := Classical.choose_spec (prev i)
  have rest (i : Sites r D.tail) : Segment D A levels f i.val (Q i) :=
    B.cut (below _ i.property) (ord.2.1 _ (below _ i.property)) (e i).2
  have route (i : Sites r D.tail) :=
    v.route i (Q i) (rest i) (below _ i.property) (e i).1
  exact ⟨⟨⟨B.sets,B.geo.apart,v.carrier below,Q,fun i => (route i).base,
    fun i => (route i).order,fun i x => B.trim (Q := Q i) x i.property (e i).2⟩,
    v,ord,below,fun i => (e i).1,rest⟩⟩

namespace Frame
variable (F : B.Frame N s)

theorem head (x : L.Cond) : F.toFamily.head x = B.head x :=
  F.toFamily.unique x _ (B.extra x)

theorem chain (i : Sites r D.tail) (x : L.Cond) :
    (F.rest i).head (F.toFamily.cut i x) = F.toFamily.head x :=
  (F.rest i).headEq _ _ (B.geo.extra _ i.property (F.toFamily.extra x) (F.toFamily.trimmed i x))

theorem compare (x y : L.Cond) (i : Sites r D.tail) :
    D.compare f i.val x.val y.val ↔ F.toFamily.Local i x y :=
  B.localOrder x y i.property (F.reports i) (z := F.toFamily.cut i x) (F.toFamily.trimmed i x)

theorem orderRead (x y : L.Cond) : Reads r L.graph x.val y.val ↔ F.toFamily.Le x y := by
  change L.order.le x y ↔ _
  constructor
  · intro h
    refine ⟨by rw [F.head,F.head]; exact B.headLe h,?_⟩
    intro i
    exact (F.compare x y i).mp (((B.le _ _).mp h).2 _ i.property (F.all _ i.property))
  intro h
  refine B.makeLe x y ?_ ?_
  · rw [← F.head x,← F.head y]
    exact h.1
  intro i l _
  exact (F.compare x y ⟨i,l⟩).mpr (h.2 _)

end Frame
end Segment
#print axioms Segment.View.frame
#print axioms Segment.Frame.orderRead
end LTF.CHOICE.Lift.Iteration
