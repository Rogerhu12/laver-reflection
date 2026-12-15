import LTF.CHOICE.LiftInsert

/-! A successor coordinate whose domain height is a check ordinal.
Only the chosen column must accept all elements of the ground set b.
The added name needs its two nested ordered pairs in the name pool. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P Q : Poset r} {H : P.Cond → Prop}
  {b d k l i j c β x y u v n t : X} {S : Base r}

variable {π : Projection Q.order P.order} {e pool cut : X}

structure Column (S : Base r) (P Q : Poset r) (b i j d k l pool : X) : Prop where
  key : ∀ {G : Q.Cond → Prop} (C : Q.Context G),
    ∃ a, C.mem (C.check S j) a ∧ Collapse.Product C.mem (C.check S d) a (C.eval k)
  regular : ∀ {G : Q.Cond → Prop} (C : Q.Context G), Collapse.Regular C.mem (C.check S d)
  allowed : ∀ {G : Q.Cond → Prop} (C : Q.Context G), ∀ u x w,
    r u d → r x b → OP r u j w → Reads C.mem (C.eval l) (C.check S w) (C.check S x)
  room : ∀ u x w a, r u d → r x b → OP r u j w → OP r w x a → r (Q.checkName S a) pool

def Usable (S : Base r) (Q : Poset r) (d k l pool n : X) :=
  Ladder.Level r pool Q.base n ∧ ∀ {G : Q.Cond → Prop} (C : Q.Context G),
    Collapse.Condition C.mem (C.check S d) (C.eval k) (C.eval l) (C.eval n)

structure Writes (S : Base r) (π : Projection Q.order P.order) (i e d k l pool : X) : Prop where
  sound : Sound S π i
  old : ∀ p : P.Cond, ∀ n, Stock.Default r e p.val i n → Usable S Q d k l pool n
  splice : ∀ (p : P.Cond) q, Q.order.le q (π.down p) →
    ∀ n, Stock.Default r e p.val i n → Stock.Default r e (π.splice p q).val i n
  put : ∀ (p : P.Cond) n m, Stock.Default r e p.val i n → Usable S Q d k l pool m →
    (∀ {G : Q.Cond → Prop} (C : Q.Context G) z, C.mem z (C.eval n) → C.mem z (C.eval m)) →
    ∃ q : P.Cond, P.order.le q p ∧ π.down q = π.down p ∧ Reads r q.val i m

namespace Column
variable (D : Column S P Q b i j d k l pool)
include D

theorem emptyKey {G : Q.Cond → Prop} (C : Q.Context G) (h : Usable S Q d k l pool n) :
    ∃ u w, r u d ∧ OP r u j w ∧ ¬ Collapse.Located C.mem (C.eval n) (C.check S w) := by
  obtain ⟨a,m,f⟩ := D.key C
  obtain ⟨y,z,v,o,_,e⟩ := (h.2 C).vacant f (Poset.sets C S.toSets) m
  obtain ⟨u,g,rfl⟩ := (C.checkTrace S d y).mp v
  obtain ⟨w,q⟩ := S.rows.op u j
  have eq := (Poset.sets C S.toSets).pairEq ((C.initial S).pair_up q) o
  exact ⟨u,w,g,q,by rwa [eq]⟩

theorem added {m a w : X} {q : Q.Cond} (h : Usable S Q d k l pool n)
    (r' : r u d) (mx : r x b) (o : OP r u j w) (v : OP r w x a)
    (empty : ∀ {G : Q.Cond → Prop} (C : Q.Context G),
      G q → ¬ Collapse.Located C.mem (C.eval n) (C.check S w))
    (z : Attach r n (Q.checkName S a) q.val m) : Usable S Q d k l pool m := by
  refine ⟨Attach.level (p := q) z h.1 (D.room u x w a r' mx o v),?_⟩
  intro H C
  obtain ⟨t,mt,k'⟩ := D.key C
  have key : C.mem (C.check S w) (C.eval k) :=
    (k' _).mpr ⟨_,_,((C.initial S).edge _ _).mp r',mt,(C.initial S).pair_up o⟩
  exact Attach.legal C (p := q) z v (h.2 C) (D.regular C) key (D.allowed C u x w r' mx o)
    (empty C)

end Column
#print axioms Column.added
end LTF.CHOICE.Lift
