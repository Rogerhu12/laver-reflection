import LTF.CHOICE.TapeLimit
import LTF.CHOICE.TapeSegmentRows

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

open G Henkin.ZFData
open TOP2.RangeCut (Point Inside)
open TOP2.RangeCut.Transitive (inside_entry inside_maps inside_pair inside_double)
variable {l a b V W x y : X}

variable {A : X}

theorem subInside (cl : Closed r A) (x y : Point r A) :
    Sub (Inside r A) x y ↔ Sub r x.val y.val :=
  ⟨fun h z g => h ⟨z,cl _ x.property z g⟩ g,fun h z => h z.val⟩

theorem powBelow (lim : Limit r l) (stage : RankStage r l A)
    (h : r x A) (p : ∀ u, r u y ↔ Sub r u x) : r y A := by
  obtain ⟨s,H,step,_,total,top,law⟩ := stage
  obtain ⟨i,V,m,v,d⟩ := (law _ _ top x).mp h
  obtain ⟨j,k,t⟩ := lim.2.2 _ m
  obtain ⟨W,w,_⟩ := total j ((step j).mpr (.inl k))
  refine (law _ _ top y).mpr ⟨j,W,k,w,?_⟩
  intro z n
  exact (law _ _ w z).mpr ⟨i,V,t,v,fun u b => d u ((p z).mp n u b)⟩

theorem unionBelow (bound : TOP2.RankBound r A)
    (h : r x A) (p : ∀ u, r u y ↔ ∃ t, r t x ∧ r u t) : r y A := by
  obtain ⟨C,_,cl,a,_,put⟩ := bound.common x x h h
  apply put
  intro z m
  obtain ⟨t,g,k⟩ := (p z).mp m
  exact cl _ (cl _ a _ g) _ k

include D in
theorem segmentUnion (bound : TOP2.RankBound r A) (x : Point r A) :
    Row (Inside r A) (fun y => ∃ t, Inside r A t x ∧ Inside r A y t) := by
  obtain ⟨u,p⟩ := D.base.union x.val
  refine ⟨⟨u,unionBelow bound x.property p⟩,fun y => (p y.val).trans ?_⟩
  exact ⟨fun ⟨t,h,k⟩ => ⟨⟨t,bound.closed _ x.property _ h⟩,h,k⟩,
    fun ⟨t,h,k⟩ => ⟨t.val,h,k⟩⟩

include D in
theorem segmentPower (lim : Limit r l) (stage : RankStage r l A) (x : Point r A) :
    Row (Inside r A) (fun y => Sub (Inside r A) y x) := by
  obtain ⟨u,p⟩ := D.base.power x.val
  exact ⟨⟨u,powBelow lim stage x.property p⟩,
    fun y => (p y.val).trans (subInside (D.bound lim stage).closed y x).symm⟩

include D in
theorem segmentExt (cl : Closed r A) (x y : Point r A)
    (h : ∀ z, Inside r A z x ↔ Inside r A z y) : x = y :=
  Subtype.ext (D.base.ext _ _ fun z =>
    ⟨fun g => (h ⟨z,cl _ x.property _ g⟩).mp g,
      fun g => (h ⟨z,cl _ y.property _ g⟩).mpr g⟩)

include D in
theorem segmentFoundation (cl : Closed r A) (a : Point r A)
    (h : ∃ x, Inside r A x a) :
    ∃ x, Inside r A x a ∧ ∀ y, Inside r A y x → ¬ Inside r A y a := by
  obtain ⟨x,m⟩ := h
  obtain ⟨y,n,t⟩ := D.base.foundation a.val ⟨x.val,m⟩
  exact ⟨⟨y,cl _ a.property _ n⟩,n,fun z => t z.val⟩

include D in
theorem segmentPair (bound : TOP2.RankBound r A) (x y : Point r A) :
    ∃ p, Double (Inside r A) x y p := by
  obtain ⟨p,h⟩ := D.base.rows.two x.val y.val
  let z : Point r A := ⟨p,bound.doubleton x.property y.property h⟩
  exact ⟨z,(inside_double bound.closed z x y).mpr h⟩

#print axioms segmentPower
end LTF.CHOICE.TapeModel.Data
