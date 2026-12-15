import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseProduct
import LTF.CHOICE.LiftGround

/-! A ground predicate need only be refinable below the members
of the filter.  Deciding whether a refinement exists gives an
actual hit, using separation in the ground model. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {P Q T : LTF.CHOICE.Poset r}
  {H : P.Cond → Prop}

theorem groundHit (S : Sets r) (h : P.Ground H) {E : P.Cond → Prop}
    (stored : ∃ b, ∀ p : P.Cond, r p.val b ↔ E p)
    (refineAt : ∀ p, H p → ∃ q, P.order.le q p ∧ E q) : ∃ q, H q ∧ E q := by
  obtain ⟨b,e⟩ := stored
  let D := fun p => r p b ∨ ∀ q, r q P.base → Reads r P.graph q p → ¬ r q b
  have dp : TypedPure r id D := by
    unfold D
    apply TypedPure.either (.mem .root (.param b))
    apply TypedPure.all
    exact .imp (.mem .top (.param P.base)) (.imp (TypedPure.reads (.param P.graph) .top (.wk .root))
      (.neg (.mem .top (.param b))))
  obtain ⟨p,hp⟩ := h.inhabited
  have dense : P.order.DenseBelow p (fun q => D q.val) := by
    intro q _
    by_cases a : ∃ u, P.order.le u q ∧ E u
    · obtain ⟨u,l,m⟩ := a
      exact ⟨u,l,.inl ((e u).mpr m)⟩
    exact ⟨q,P.order.refl _,.inr (fun u mu l k => a ⟨⟨u,mu⟩,l,(e ⟨u,mu⟩).mp k⟩)⟩
  obtain ⟨q,hq,m|n⟩ := h.meets (S.sep _ dp) hp dense
  · exact ⟨q,hq,(e q).mp m⟩
  obtain ⟨u,l,m⟩ := refineAt q hq
  exact (n u.val u.property l ((e u).mpr m)).elim

namespace Factors
variable (f : Factors P Q T)

theorem projectGround (S : Sets r) (h : P.Ground H) :
    Q.Ground (f.projection.project H) := by
  obtain ⟨g,_,m⟩ := f.leftGraph
  exact Lift.groundProject h S.sep (π := f.projection) (graph := g) m

theorem stored (S : Sets r) {D : X → X → Prop} (dp : Formula r D) :
    ∃ b, ∀ p : P.Cond, r p.val b ↔ D (f.right p).val (f.left p).val := by
  obtain ⟨l,_,a⟩ := f.leftGraph
  obtain ⟨k,_,c⟩ := f.rightGraph
  let F := fun p => ∃ x y, Reads r k p x ∧ Reads r l p y ∧ D x y
  have pureF : TypedPure r id F := by
    unfold F
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param k) (.wk (.wk .root)) (.wk .top))
      (.both (TypedPure.reads (.param l) (.wk (.wk .root)) .top) (dp (.wk .top) .top))
  obtain ⟨b,m⟩ := S.sep _ pureF P.base
  refine ⟨b,?_⟩
  intro p
  apply (m p.val).trans
  constructor
  · rintro ⟨_,x,y,e,g,t⟩
    rwa [(c p x).mp e,(a p y).mp g]
  exact fun e => ⟨p.property,_,_,(c p _).mpr rfl,(a p _).mpr rfl,e⟩

theorem meet (S : Sets r) (h : P.Ground H) {D : X → X → Prop} (dp : Formula r D)
    (mono : ∀ x, Q.order.Open (fun p => D x p.val))
    (dense : ∀ p, H p → ∃ t : T.Cond, T.order.le t (f.right p) ∧
      ∃ q : Q.Cond, f.projection.project H q ∧ D t.val q.val) :
    ∃ p, H p ∧ D (f.right p).val (f.left p).val := by
  apply groundHit S h (f.stored S dp)
  intro p hp
  obtain ⟨t,l,q,⟨u,hu,m⟩,e⟩ := dense p hp
  obtain ⟨v,_,a,b⟩ := h.directed hp hu
  have k := (f.order v p).mp a
  have w := (f.order v u).mp b
  refine ⟨f.combine (f.left v) t,(f.order _ _).mpr ?_,?_⟩
  · rw [f.first,f.second]
    exact ⟨k.1,l⟩
  rw [f.first,f.second]
  exact mono t.val (Q.order.trans w.1 m) e

end Factors
#print axioms Factors.meet
end LTF.CHOICE.Collapse
