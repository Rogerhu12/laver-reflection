import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseAbsolute
import LTF.CHOICE.CollapseLeft

/-! The equality of a bounded family of ground names can be
tested inside any initial extension containing the ground filter. -/
namespace LTF.CHOICE.Collapse.Valuation
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {inc : X → Y}
  {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop} (C : P.Context H) {F : Y}

def FilterSet (P : LTF.CHOICE.Poset r) (H : P.Cond → Prop)
    (s : Y → Y → Prop) (inc : X → Y) (F : Y) :=
  ∀ z, s z F ↔ ∃ p : P.Cond, H p ∧ inc p.val = z

theorem cellUp (I : Initial r s inc) (c p x y : X) :
    Cell r c p x y ↔ Cell s (inc c) (inc p) (inc x) (inc y) := by
  constructor
  · rintro ⟨k,m,o⟩
    exact ⟨inc k,I.read_up m,I.pair_up o⟩
  rintro ⟨z,m,o⟩
  obtain ⟨a,k,eq,rfl,e⟩ := oldEntry I m
  obtain ⟨b,d,h,l,q⟩ := I.pair_down o
  rw [← I.inject a p eq,← I.inject b x h,← I.inject d y l]
  exact ⟨k,e,q⟩

theorem traceEq (I : Initial r s inc) (g : FilterSet P H s inc F) (U : X) :
    ∃ R, Formula s R ∧ ∀ a b, r a U → r b U →
      (R (inc a) (inc b) ↔ C.eval a = C.eval b) := by
  have d : Formula₃ r (fun p a b => P.Equates p a b) := by
    intro Γ instScope p a b hp ha hb
    exact P.pureEquates hp ha hb
  obtain ⟨c,h⟩ := localRelation C.rows C.sep (R := fun p a b => P.Equates p a b) d P.base U
  let R := fun x y => ∃ p, s p F ∧ Cell s (inc c) p x y
  refine ⟨R,?_,?_⟩
  · intro Γ instScope x y hx hy
    unfold R
    apply TypedPure.ex
    exact .both (.mem .top (.param F)) (pureCell (.param (inc c)) .top (.wk hx) (.wk hy))
  intro a b ma mb
  refine Iff.trans ?_ C.eq_eval.symm
  constructor
  · rintro ⟨p,m,k⟩
    obtain ⟨q,mq,rfl⟩ := (g _).mp m
    exact ⟨q,mq,((h _ _ _).mp ((cellUp I _ _ _ _).mpr k)).2.2.2⟩
  rintro ⟨q,mq,e⟩
  exact ⟨inc q.val,(g _).mpr ⟨q,mq,rfl⟩,
    (cellUp I _ _ _ _).mp ((h _ _ _).mpr ⟨q.property,ma,mb,e⟩)⟩

theorem nameInduction (I : Initial r s inc) (D : Base s)
    {U : X} (cl : Closed r U) {A : X → Prop} {V : Y → Prop}
    (dp : Unary s V) (trace : ∀ x, r x U → (V (inc x) ↔ A x))
    (step : ∀ x, r x U → (∀ a p, Reads r x a p → A a) → A x) :
    ∀ x, r x U → A x := by
  have bad : Unary s (fun y => s y (inc U) ∧ ¬ V y) := by
    intro Γ instScope y hy
    exact .both (.mem hy (.param (inc U))) (.neg (dp hy))
  intro x mx
  apply Classical.byContradiction
  intro no
  obtain ⟨z,⟨m,n⟩,first⟩ := nameMinimum (Q := fun y => s y (inc U) ∧ ¬ V y) D.rows D.sep D.foundation bad
    ⟨inc x,(I.edge _ _).mp mx,fun k => no ((trace x mx).mp k)⟩
  obtain ⟨u,mu,rfl⟩ := (initialTrace I U z).mp m
  apply n
  apply (trace u mu).mpr
  apply step u mu
  intro a p e
  have ma := closedSubname cl mu e
  apply (trace a ma).mp
  exact Classical.byContradiction (fun k => first _ _ (I.read_up e) ⟨(I.edge _ _).mp ma,k⟩)

#print axioms traceEq
end LTF.CHOICE.Collapse.Valuation
