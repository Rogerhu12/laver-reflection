import LTF.CHOICE.Scope
import LTF.CHOICE.LiftTailRise
import LTF.CHOICE.CollapseRecombine

/-! A surjective presentation of a forcing preorder may identify
equivalent conditions. The interpretation of its generic filter is
recoverable from the filter on the target. -/
namespace LTF.CHOICE.Lift
open LTF.G Collapse Collapse.Valuation
variable {X : Type} {r : X → X → Prop} {P Q : Poset r} {H : P.Cond → Prop} {S : Base r}

structure Reduction (P Q : Poset r) where
  send : P.Cond → Q.Cond
  graph : GroundMap P Q send
  onto : ∀ y, ∃ x, send x = y
  le : ∀ x y, P.order.le x y ↔ Q.order.le (send x) (send y)

namespace Reduction
variable (D : Reduction P Q)

def image (H : P.Cond → Prop) : Q.Cond → Prop := Projected P Q D.send H

theorem hit (h : P.Ground H) (x : P.Cond) : D.image H (D.send x) ↔ H x := by
  refine ⟨?_,fun m => ⟨x,m,Q.order.refl _⟩⟩
  rintro ⟨y,hy,l⟩
  exact h.up ((D.le y x).mpr l) hy

theorem generic (S : Base r) (h : P.Ground H) : Q.Ground (D.image H) := by
  obtain ⟨z,hz⟩ := h.inhabited
  refine ⟨⟨⟨D.send z,(D.hit h z).mpr hz⟩,?_,?_⟩,?_⟩
  · rintro x y l ⟨p,hp,k⟩
    exact ⟨p,hp,Q.order.trans k l⟩
  · rintro x y ⟨p,hp,k⟩ ⟨q,hq,l⟩
    obtain ⟨u,hu,v,w⟩ := h.directed hp hq
    exact ⟨D.send u,(D.hit h u).mpr hu,Q.order.trans ((D.le _ _).mp v) k,
      Q.order.trans ((D.le _ _).mp w) l⟩
  rintro A x ⟨p,hp,k⟩ dense
  obtain ⟨f,_,e⟩ := D.graph
  have dp : TypedPure r id (fun p => ∃ y, Reads r f p y ∧ r y A) := by
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param f) (.wk .root) .top) (.mem .top (.param A))
  have pull : P.order.DenseBelow p (fun q => ∃ y, Reads r f q.val y ∧ r y A) := by
    intro q l
    obtain ⟨v,m,n⟩ := dense _ (Q.order.trans ((D.le _ _).mp l) k)
    obtain ⟨u,rfl⟩ := D.onto v
    exact ⟨u,(D.le _ _).mpr m,_,(e u _).mpr rfl,n⟩
  obtain ⟨q,hq,y,m,n⟩ := h.meets (S.sep _ dp) hp pull
  exact ⟨D.send q,(D.hit h q).mpr hq,by rw [(e q y).mp m]; exact n⟩

theorem context (S : Base r) (C : P.Context H) : Q.Context (D.image H) :=
  ⟨S.rows,S.sep,D.generic S C.gen⟩

theorem previous (S : Base r) (h : P.Ground H)
    (E : Q.Context (D.image H)) : ∃ F, FilterSet P H E.mem (E.check S) F := by
  obtain ⟨A,a⟩ := E.checkedFilter S
  have e : FilterSet Q (D.image H) E.mem (E.check S) A := a
  obtain ⟨U,d,t⟩ := D.graph.test (E.initial S) A
  obtain ⟨F,k⟩ := (E.base S).sep _ (d .root) (E.check S P.base)
  refine ⟨F,?_⟩
  intro z
  apply (k z).trans
  constructor
  · rintro ⟨m,l⟩
    obtain ⟨x,mx,rfl⟩ := (E.checkTrace S _ _).mp m
    let p : P.Cond := ⟨x,mx⟩
    exact ⟨p,(D.hit h p).mp ((e.old (E.initial S) _).mp ((t p).mp l)),rfl⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨((E.initial S).edge _ _).mp p.property,
    (t p).mpr ((e.old (E.initial S) _).mpr ((D.hit h p).mpr hp))⟩

end Reduction
#print axioms Reduction.generic
end LTF.CHOICE.Lift
