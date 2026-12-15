import LTF.CHOICE.LiftCount

/-! Restriction between two arbitrary prefix forcings. This reuses
replacement in the total iteration with empty padding at the upper end. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s d k l e j pool β : X}
  {B : Segment D A levels f t L} {N : Network P}
  {F : B.Frame N s} {i : Sites r D.tail} {S : Base r}

namespace Frame
variable (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  {a b : Sites r D.tail}


noncomputable abbrev starter := F.initial (fun c h => (limits c h).1)

noncomputable def padAt (b : Sites r D.tail) (x : (F.side b).Cond) : L.Cond :=
  (F.starter limits).pad b x

theorem padOrder {x y : (F.side b).Cond} (l : (F.side b).order.le x y) :
    L.order.le (F.padAt limits b x) (F.padAt limits b y) := by
  let h := F.starter limits
  have m := (h.compare b (h.pad b x) (h.pad b y)).mp (by rwa [h.cutPad,h.cutPad])
  apply (F.orderRead _ _).mpr
  refine ⟨m.1,?_⟩
  intro i H C hp n k
  by_cases t : r i.val b.val
  · exact m.2 i t C hp n k
  exact (t (((h.graph b y).read.mp k).1)).elim

theorem trimSub (l : ∀ z, r z a.val → r z b.val) (x : L.Cond) :
    F.toFamily.cut a (F.padAt limits b (F.toFamily.cut b x)) = F.toFamily.cut a x := by
  exact Subtype.ext (((F.toFamily.trimmed b x).comp
    (F.toFamily.trimmed a (F.padAt limits b (F.toFamily.cut b x))) l).unique
      B.sets (F.toFamily.trimmed a x))

noncomputable def betweenSub (l : ∀ z, r z a.val → r z b.val) :
    Projection (F.side a).order (F.side b).order where
  down x := F.toFamily.cut a (F.padAt limits b x)
  splice x p := F.toFamily.cut b ((F.atCut limits a).splice (F.padAt limits b x) p)
  mono := fun {_ _} m => (F.atCut limits a).mono (F.padOrder limits m)
  cut := by
    intro x p m
    rw [F.trimSub limits (a := a) (b := b) l]
    exact (F.atCut limits a).cut (p := F.padAt limits b x) m
  strengthen := by
    intro x p m
    have h := (F.atCut limits b).mono ((F.atCut limits a).strengthen
      (p := F.padAt limits b x) m)
    change (F.side b).order.le _ (F.toFamily.cut b ((F.starter limits).pad b x)) at h
    rw [(F.starter limits).cutPad] at h
    exact h
  glb := by
    intro x y p m n d
    have h := (F.atCut limits b).mono ((F.atCut limits a).glb m (F.padOrder limits n) d)
    change (F.side b).order.le (F.toFamily.cut b ((F.starter limits).pad b y)) _ at h
    rw [(F.starter limits).cutPad] at h
    exact h

theorem trimTwice (l : r a.val b.val) (x : L.Cond) :
    F.toFamily.cut a (F.padAt limits b (F.toFamily.cut b x)) = F.toFamily.cut a x :=
  F.trimSub limits (a := a) (b := b) (F.ord.2.1 _ (F.all _ b.property) _ l) x

noncomputable def between (l : r a.val b.val) :
    Projection (F.side a).order (F.side b).order :=
  F.betweenSub limits (a := a) (b := b) (F.ord.2.1 _ (F.all _ b.property) _ l)

theorem betweenStored (l : r a.val b.val) : ∃ g, Stored (F.between limits l) g := by
  obtain ⟨g,k⟩ := F.atStored limits a
  exact ⟨g,fun p => k (F.padAt limits b p)⟩

theorem betweenProject (l : r a.val b.val) (G : L.Cond → Prop) :
    (F.atCut limits a).project G =
      (F.between limits l).project ((F.atCut limits b).project G) := by
  funext p
  apply propext
  have m (x : L.Cond) : (F.between limits l).down ((F.atCut limits b).down x) =
      (F.atCut limits a).down x := F.trimTwice limits l x
  constructor
  · rintro ⟨x,h,k⟩
    exact ⟨_,⟨x,h,(F.side b).order.refl _⟩,by rw [m]; exact k⟩
  rintro ⟨y,⟨x,h,k⟩,d⟩
  have u := (F.between limits l).mono k
  rw [m] at u
  exact ⟨x,h,(F.side a).order.trans u d⟩

end Frame
#print axioms Frame.betweenProject
end LTF.CHOICE.Lift.Iteration.Segment
