import LTF.CHOICE.Scope
import LTF.CHOICE.CodeTransfer

namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop} {F G' Q R : Predicate}

def atName (Q : Predicate) (P : Poset r) (a : Nat → X) (p : X) :=
  Q r (triple a P.base P.graph p)

structure Interprets (F Q : Predicate) : Prop where
  code : Coded Q
  mono : ∀ {X : Type} {r : X → X → Prop} (P : Poset r),
    Rows r → CutsFor r → ∀ (a : Nat → X) {p q : P.Cond},
    P.order.le q p → atName Q P a p.val → atName Q P a q.val
  truth : ∀ {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
    (C : P.Context H) (a : Nat → X), F C.mem (fun n => C.eval (a n)) ↔
      ∃ p : P.Cond, H p ∧ atName Q P a p.val

namespace Interprets

theorem eq (i j : Nat) : Interprets (fun _ a => a i = a j)
    (fun r a => Lift.Raw.Equates r (a 1) (a 2) (a 0) (a (i+3)) (a (j+3))) where
  code := Coded.equates
  mono := by
    intro X r P rows sep a p q h t
    change P.Equates p.val (a i) (a j) at t
    exact t.weaken rows sep p.property (Poset.belowOfLe h)
  truth C a := C.eq_eval

theorem mem (i j : Nat) : Interprets (fun r a => r (a i) (a j))
    (fun r a => ∃ z, Lift.Raw.Active r (a 1) (a 2) (a (j+3)) (a 0) z ∧
      Lift.Raw.Equates r (a 1) (a 2) (a 0) (a (i+3)) z) where
  code := Coded.linked
  mono := by
    rintro X r P rows sep a p q h ⟨z,m,t⟩
    change P.Active (a j) p.val z at m
    change P.Equates p.val (a i) z at t
    exact ⟨z,m.mono p.property (Poset.belowOfLe h),t.weaken rows sep p.property (Poset.belowOfLe h)⟩
  truth C a := C.activeAt (a i) (a j)

theorem both (u : Interprets F Q) (v : Interprets G' R) :
    Interprets (fun r a => F r a ∧ G' r a) (fun r a => Q r a ∧ R r a) := by
  refine ⟨u.code.both v.code,?_,?_⟩
  · intro X r P rows sep a p q l t
    exact ⟨u.mono P rows sep a l t.1,v.mono P rows sep a l t.2⟩
  intro X r P H C a
  rw [u.truth C a,v.truth C a]
  constructor
  · rintro ⟨⟨p,m,b⟩,⟨q,h,c⟩⟩
    obtain ⟨z,g,i,j⟩ := C.gen.meet m h
    exact ⟨z,g,u.mono P C.rows C.sep a i b,v.mono P C.rows C.sep a j c⟩
  exact fun ⟨z,h,b,c⟩ => ⟨⟨z,h,b⟩,z,h,c⟩

theorem pureAt (u : Interprets F Q) (P : Poset r) (a : Nat → X)
    {Γ : Type} [Scope X Γ] {p : Γ → X} (h : SlotVar id p) :
    TypedPure r id (fun z => atName Q P a (p z)) := by
  apply u.code.pure (fun z => triple a P.base P.graph (p z))
  rintro (_|j)
  · exact h
  exact .param _

theorem neg (u : Interprets F Q) : Interprets (fun r a => ¬ F r a) (avoid Q) := by
  refine ⟨u.code.avoidCode,?_,?_⟩
  · intro X r P rows sep a p q h t z k
    change P.Below z q.val at k
    exact t z (k.trans (Poset.belowOfLe h) p.property)
  intro X r P H C a
  rw [u.truth C a]
  constructor
  · intro n
    obtain ⟨p,m,b|b⟩ := Poset.chooseSide C (atName Q P a) (fun h => u.pureAt P a h)
    · exact (n ⟨p,m,b⟩).elim
    exact ⟨p,m,b⟩
  rintro ⟨p,m,b⟩ ⟨q,l,c⟩
  obtain ⟨z,_,i,j⟩ := C.gen.meet m l
  exact b z.val (Poset.belowOfLe i) (u.mono P C.rows C.sep a j c)

theorem ex (u : Interprets F Q) :
    Interprets (fun r a => ∃ x, F r (push a x)) (addName Q) := by
  refine ⟨u.code.nameCode,?_,?_⟩
  · rintro X r P rows sep a p q h ⟨x,t⟩
    exact ⟨x,u.mono P rows sep (push a x) h t⟩
  intro X r P H C a
  have t (x : X) := u.truth C (push a x)
  simp only [pushMap] at t
  constructor
  · rintro ⟨z,k⟩
    obtain ⟨x,rfl⟩ := C.rep z
    obtain ⟨p,g,j⟩ := (t x).mp k
    exact ⟨p,g,x,j⟩
  rintro ⟨p,m,x,j⟩
  exact ⟨C.eval x,(t x).mpr ⟨p,m,j⟩⟩

end Interprets
#print axioms Interprets.neg
end LTF.CHOICE.Syntax
