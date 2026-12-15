import LTF.CHOICE.Scope
import LTF.CHOICE.MatchFailure

/-! The membership relation on names descends to the quotient by
generic equality. Extensionality uses the dense decision set and a
particular missing entry, without induction on external name ranks. -/
namespace LTF.CHOICE.Poset
open G Lift
variable {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  {p q : P.Cond} {x y z a b : X}

def Same (P : Poset r) (H : P.Cond → Prop) (x y : X) :=
  ∃ p, H p ∧ P.Equates p.val x y

def Member (P : Poset r) (H : P.Cond → Prop) (x y : X) :=
  ∃ p, H p ∧ ∃ a, P.Active y p.val a ∧ P.Same H x a

theorem belowOfLe (l : P.order.le p q) : P.Below p.val q.val := ⟨p.property,l⟩

structure Context (P : Poset r) (H : P.Cond → Prop) : Prop where
  rows : Rows r
  sep : CutsFor r
  gen : P.Ground H

namespace Context
variable (C : P.Context H)
include C

theorem refl (x : X) : P.Same H x x := by
  obtain ⟨p,h⟩ := C.gen.inhabited
  exact ⟨p,h,reflexive C.rows C.sep p.property _⟩

theorem symm (e : P.Same H x y) : P.Same H y x := by
  obtain ⟨p,h,k⟩ := e
  exact ⟨p,h,k.symm C.rows C.sep p.property⟩

theorem trans (e : P.Same H x y) (f : P.Same H y z) : P.Same H x z := by
  obtain ⟨s,h,k⟩ := e
  obtain ⟨t,u,v⟩ := f
  obtain ⟨w,m,l,b⟩ := C.gen.meet h u
  have i := k.weaken C.rows C.sep s.property (belowOfLe l)
  have j := v.weaken C.rows C.sep t.property (belowOfLe b)
  exact ⟨w,m,i.trans C.rows C.sep w.property j⟩

theorem left (e : P.Same H x y) (m : P.Member H x z) : P.Member H y z := by
  obtain ⟨s,h,k,l,i⟩ := m
  exact ⟨s,h,k,l,C.trans (C.symm e) i⟩

theorem fromEntry (h : H p) (m : P.Active y p.val x) : P.Member H x y :=
  ⟨p,h,x,m,C.refl x⟩

theorem fromPair (h : H p) (m : Reads r y x p.val) : P.Member H x y :=
  C.fromEntry h ⟨p.val,p.property,m,P.refl _ p.property⟩

private theorem matchEntry (h : H p) (m : P.Active x p.val a)
    (e : P.Equates p.val x y) : P.Member H a y := by
  let F := fun u => ∃ b, P.Active y u b ∧ P.Equates u a b
  have d : TypedPure r id F := by
    unfold F
    apply TypedPure.ex
    exact .both (P.pureActive (.param y) (.wk .root) .top)
      (P.pureEquates (.wk .root) (.param a) .top)
  have l : P.order.DenseBelow p (fun q => F q.val) := by
    intro q k
    obtain ⟨u,b,t,v,w⟩ := e.matches.1 q.val (belowOfLe k) a
      (m.mono p.property (belowOfLe k))
    exact ⟨⟨u,t.1⟩,t.2,b,v,w⟩
  obtain ⟨q,k,b,t,v⟩ := C.gen.meets (C.sep _ d) h l
  exact ⟨q,k,b,t,q,k,v⟩

theorem right (e : P.Same H x y) (m : P.Member H a x) : P.Member H a y := by
  obtain ⟨p,h,k⟩ := e
  obtain ⟨q,l,b,t,s⟩ := m
  obtain ⟨w,f,i,j⟩ := C.gen.meet h l
  exact C.left (C.symm s) (C.matchEntry f (t.mono q.property (belowOfLe j))
    (k.weaken C.rows C.sep p.property (belowOfLe i)))

theorem respects (h : P.Same H a b) (e : P.Same H x y) :
    P.Member H a x ↔ P.Member H b y :=
  ⟨fun m => C.right e (C.left h m),fun m => C.right (C.symm e) (C.left (C.symm h) m)⟩

theorem separate (h : H p) (m : P.Missing p.val x y) :
    ∃ a, P.Member H a x ∧ ¬ P.Member H a y := by
  obtain ⟨a,v,k⟩ := m
  refine ⟨a,C.fromEntry h v,?_⟩
  rintro ⟨q,i,b,t,u,j,e⟩
  obtain ⟨s,_,l,g,f⟩ := C.gen.three h i j
  exact k s.val b (belowOfLe l) (t.mono q.property (belowOfLe g))
    (e.weaken C.rows C.sep u.property (belowOfLe f))

theorem ext (e : ∀ a, P.Member H a x ↔ P.Member H a y) : P.Same H x y := by
  obtain ⟨q,h,v|m|m⟩ := C.gen.decision C.rows C.sep x y
  · exact ⟨q,h,v⟩
  · obtain ⟨a,i,k⟩ := C.separate h m
    exact (k ((e a).mp i)).elim
  obtain ⟨a,i,k⟩ := C.separate h m
  exact (k ((e a).mpr i)).elim

def setoid (D : P.Context H) : Setoid X where
  r := P.Same H
  iseqv := ⟨D.refl,D.symm,D.trans⟩

end Context
#print axioms Context.ext
end LTF.CHOICE.Poset
