import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseMeet
import LTF.CHOICE.CollapseOld

/-! The second generic meets the dense sets of the first extension,
including those which were not in the original ground model. -/
namespace LTF.CHOICE.Collapse.Factors
open LTF.G
variable {X : Type} {r : X → X → Prop} {P Q T : LTF.CHOICE.Poset r}
  {H : P.Cond → Prop} (f : Factors P Q T)
  (C : Q.Context (f.projection.project H)) (B : Base r)

noncomputable def checked (t : T.Cond) : (oldOrder (C.initial B) T).Cond :=
  ⟨C.check B t.val,((C.initial B).edge _ _).mp t.property⟩

theorem checkedLe (t u : T.Cond) :
    (oldOrder (C.initial B) T).order.le (f.checked C B t) (f.checked C B u) ↔
      T.order.le t u :=
  (oldRead (C.initial B) (f := T.graph) (i := t.val) (x := u.val)).symm

theorem checkedOnto (u : (oldOrder (C.initial B) T).Cond) :
    ∃ t : T.Cond, f.checked C B t = u := by
  obtain ⟨x,m,e⟩ := (C.checkTrace B T.base u.val).mp u.property
  exact ⟨⟨x,m⟩,Subtype.ext e⟩

def tail (u : (oldOrder (C.initial B) T).Cond) :=
  ∃ p, H p ∧ (oldOrder (C.initial B) T).order.le (f.checked C B (f.right p)) u

theorem tailFilter (h : P.Ground H) :
    Lift.Filter (oldOrder (C.initial B) T).order (f.tail C B) := by
  let U := (oldOrder (C.initial B) T).order
  obtain ⟨p,hp⟩ := h.inhabited
  refine ⟨⟨f.checked C B (f.right p),p,hp,U.refl _⟩,?_,?_⟩
  · rintro u v l ⟨q,hq,e⟩
    exact ⟨q,hq,U.trans e l⟩
  rintro u v ⟨q,hq,e⟩ ⟨t,ht,g⟩
  obtain ⟨w,hw,a,b⟩ := h.directed hq ht
  exact ⟨f.checked C B (f.right w),⟨w,hw,U.refl _⟩,
    U.trans ((f.checkedLe C B _ _).mpr ((f.order _ _).mp a).2) e,
    U.trans ((f.checkedLe C B _ _).mpr ((f.order _ _).mp b).2) g⟩

theorem checkPredicate (A : C.Universe) :
    ∃ D, Formula r D ∧ (∀ x, Q.order.Open (fun p => D x p.val)) ∧
      ∀ x, C.mem (C.check B x) A ↔ ∃ q : Q.Cond, f.projection.project H q ∧ D x q.val := by
  have dp : TypedPure C.mem id (fun y => C.mem y A) := .mem .root (.param A)
  obtain ⟨R,d,mono,read⟩ := LTF.CHOICE.Poset.unary C dp
  let D := fun x p => ∃ a, Q.checkName B x = a ∧ R a p
  refine ⟨D,?_,?_,?_⟩
  · intro Γ instScope x p hx hp
    unfold D
    apply TypedPure.ex
    exact .both (Q.checkDef B (.wk hx) .top) (d .top (.wk hp))
  · rintro x p q l ⟨a,e,m⟩
    exact ⟨a,e,mono a l m⟩
  intro x
  apply (read (Q.checkName B x)).trans
  constructor
  · rintro ⟨q,hq,m⟩
    exact ⟨q,hq,_,rfl,m⟩
  rintro ⟨q,hq,_,rfl,m⟩
  exact ⟨q,hq,m⟩

theorem secondGround (h : P.Ground H) :
    (oldOrder (C.initial B) T).Ground (f.tail C B) := by
  refine ⟨f.tailFilter C B h,?_⟩
  rintro A u ⟨w,hw,wu⟩ dense
  obtain ⟨D,d,mono,read⟩ := f.checkPredicate C B A
  have each : ∀ p, H p → ∃ t : T.Cond, T.order.le t (f.right p) ∧
      ∃ q : Q.Cond, f.projection.project H q ∧ D t.val q.val := by
    intro p hp
    obtain ⟨z,_,e,k⟩ := h.directed hp hw
    have l := ((f.order z w).mp k).2
    obtain ⟨v,b,c⟩ := dense _
      ((oldOrder (C.initial B) T).order.trans ((f.checkedLe C B _ _).mpr l) wu)
    obtain ⟨t,rfl⟩ := f.checkedOnto C B v
    exact ⟨t,T.order.trans ((f.checkedLe C B _ _).mp b) ((f.order z p).mp e).2,
      (read t.val).mp c⟩
  obtain ⟨p,hp,m⟩ := f.meet B.toSets h d mono each
  exact ⟨f.checked C B (f.right p),⟨p,hp,(oldOrder (C.initial B) T).order.refl _⟩,
    (read _).mpr ⟨f.left p,⟨p,hp,Q.order.refl _⟩,m⟩⟩

#print axioms secondGround
end LTF.CHOICE.Collapse.Factors
