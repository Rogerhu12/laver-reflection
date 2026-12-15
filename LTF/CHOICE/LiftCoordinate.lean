import LTF.CHOICE.Scope
import LTF.CHOICE.LiftStockName

/-! A final coordinate is read as an internal function on checked
upper conditions. A missing mark is assigned one fixed empty name. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}
open Collapse
variable {d k l pool n m i e : X}

structure Final (π : Projection P.order L.order) (d k l pool i : X) : Prop where
  one : ∀ x : L.Cond, ∀ n m, Reads r x.val i n → Reads r x.val i m → n = m
  old : ∀ x : L.Cond, ∀ n, Reads r x.val i n → Eligible P d k l pool n
  add : ∀ p : P.Cond, ∀ n, Eligible P d k l pool n →
    ∃ x : L.Cond, π.down x = p ∧ Reads r x.val i n
  splice : ∀ x : L.Cond, ∀ p, P.order.le p (π.down x) →
    ∀ n, Reads r (π.splice x p).val i n ↔ Reads r x.val i n
  order : ∀ x y : L.Cond, L.order.le x y ↔ P.order.le (π.down x) (π.down y) ∧
    Stock.Extends P (π.down x) i x.val y.val

theorem defaultGraph (C : P.Context H) (S : Base r) (L : Poset r) (e i : X) :
    ∃ f, ∀ a b, Reads C.mem f a b ↔ ∃ x : L.Cond, ∃ n,
      Stock.Default r e x.val i n ∧ C.check S x.val = a ∧ C.eval n = b := by
  let R := fun (_ : X) a n => ∃ x, r x L.base ∧ P.checkName S x = a ∧ Stock.Default r e x i n
  have dp : Formula₃ r R := by
    intro Γ instScope p a n _ ha hn
    unfold R
    apply TypedPure.ex
    exact .both (.mem .top (.param L.base)) (.both (P.checkDef S .top (.wk ha))
      (Stock.defaultFormula r e .top (.param i) (.wk hn)))
  obtain ⟨t,m,_⟩ := checkBound S P L.base L.base
  obtain ⟨b,l,j,c⟩ := S.rows.common L.base e
  obtain ⟨v,q,w,z⟩ := S.rows.common t b
  have low (p a n : X) (h : R p a n) : r a v ∧ r n v := by
    obtain ⟨x,mx,rfl,k⟩ := h
    refine ⟨z _ q _ (m _ mx),z _ w _ ?_⟩
    rcases k with ⟨u,f,g,y,_,s,d⟩|⟨rfl,_⟩
    · exact c _ (c _ (c _ (c _ l _ mx) _ f) _ ((d y).mpr (.inr rfl))) _ ((s n).mpr (.inr rfl))
    exact j
  obtain ⟨f,g⟩ := relationName C S.toSets dp v low
  refine ⟨f,?_⟩
  intro a u
  apply (g _ _).trans
  constructor
  · rintro ⟨_,_,_,n,⟨x,h,rfl,d⟩,w',k⟩
    exact ⟨⟨x,h⟩,n,d,w',k⟩
  rintro ⟨x,n,d,rfl,rfl⟩
  obtain ⟨p,hp⟩ := C.gen.inhabited
  exact ⟨p,hp,_,n,⟨x.val,x.property,rfl,d⟩,rfl,rfl⟩

namespace Final
variable (D : Final π d k l pool i)
include D

theorem same {x : L.Cond} (a : Stock.Default r e x.val i n)
    (b : Stock.Default r e x.val i m) : n = m := by
  rcases a with v|⟨rfl,v⟩ <;> rcases b with w|⟨rfl,w⟩
  · exact D.one x n m v w
  · exact (w _ v).elim
  · exact (v _ w).elim
  rfl

theorem usable {x : L.Cond} (empty : ∀ z, ¬ r z e)
    (reg : ∀ {G : P.Cond → Prop} (E : P.Context G), Regular E.mem (E.eval d))
    (a : Stock.Default r e x.val i n) : Eligible P d k l pool n := by
  rcases a with b|⟨rfl,_⟩
  · exact D.old x n b
  refine ⟨fun z m => (empty z m).elim,?_⟩
  intro G E
  apply conditionEmpty (reg E)
  intro y my
  obtain ⟨_,_,_,⟨w,h,_⟩,_⟩ := (E.entries _ _).mp my
  exact empty w h

end Final
#print axioms defaultGraph
end LTF.CHOICE.Lift
