import LTF.CHOICE.TapeViewGraph
import LTF.CHOICE.LiftTailEmbed
import LTF.CHOICE.CollapseSegmentExtension

namespace LTF.CHOICE.Through
open G Collapse Collapse.Valuation
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {k m : X → Y} {P : Poset r} {R Q L : Poset s}
  {H : R.Cond → Prop} {K : Q.Cond → Prop} {G : L.Cond → Prop}
  {A : Base r} {B : Base s} {d : Y} {a o : X}
  {C : R.Context H} {D : Q.Context K} {J : L.Context G}

def Endpoint (C : R.Context H) (B : Base s) (J : L.Context G) (d : Y) :=
  Regular J.mem (J.check B d) ∧
    ∃ i : C.Universe → J.Universe, Initial C.mem J.mem i ∧
    (∀ x, i (C.check B x) = J.check B x) ∧
    i ((C.base B).stage (C.check B d)) = (J.base B).stage (J.check B d) ∧
    ∃ F, ∀ x, i (C.eval x) = val (J.base B) F (J.check B x)

theorem endpoint {π : Lift.Projection R.order L.order} {C : R.Context (π.project G)}
    {i : C.Universe → J.Universe} (h : Lift.Over C B J i)
    (reg : Regular J.mem (J.check B d))
    (eq : i ((C.base B).stage (C.check B d)) = (J.base B).stage (J.check B d)) :
    Endpoint C B J d := by
  obtain ⟨F,_,ev⟩ := h.filter
  exact ⟨reg,i,h.initial,h.check,eq,F,ev⟩

theorem Endpoint.restrict (h : Endpoint C B J (k a)) (A : Base r)
    (u : Carries r s k P R) (E : P.Context (u.pre H))
    (lim : Limit s d) (ran : ∀ y, s y (B.stage d) ↔ ∃ x, k x = y)
    (reg : ∀ y, s y (B.stage d) → RegularOn s y d)
    (ord : Ordinal r a) (low : s (k a) d) :
    ∃ i : E.Universe → J.Universe, Initial E.mem J.mem i ∧
    (∀ x, i (E.check A x) = J.check B (k x)) ∧
    i ((E.base A).stage (E.check A a)) = (J.base B).stage (J.check B (k a)) ∧
    ∃ F, ∀ x, i (E.eval x) = val (J.base B) F (J.check B (k x)) := by
  obtain ⟨_,v,I,c,eq,F,t⟩ := h
  have top := C.checkLimit B d lim
  obtain ⟨j,U,e,w,range,_⟩ := u.extension A B C E lim (B.stageAt lim.1) ran reg
    ((C.base B).stageAt top.1)
  have same : j ((E.base A).stage (E.check A a)) = (C.base B).stage (j (E.check A a)) := by
    apply stageStable U (E.base A) (C.base B) (E.checkOrdinal A a ord)
    rw [w]
    intro y my
    exact (range y).mp ((C.base B).stageMono top.1 (((C.initial B).edge _ _).mp low) _ my)
  refine ⟨fun x => v (j x),composite U I,fun x => (congrArg v (w x)).trans (c _),?_,
    F,fun x => (congrArg v (e x)).trans (t _)⟩
  change v (j ((E.base A).stage (E.check A a))) = _
  rw [same,w,eq]

#print axioms Endpoint.restrict
end LTF.CHOICE.Through
