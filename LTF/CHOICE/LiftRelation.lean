import LTF.CHOICE.Scope
import LTF.CHOICE.LiftPairs

/-! A pure ternary ground relation gives an internal binary relation
on values after restricting the first coordinate to the filter. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}

variable {Q : Poset r} {H : Q.Cond → Prop} {R : X → X → X → Prop}

theorem relationName (C : Q.Context H) (s : Sets r) (d : Formula₃ r R) (t : X)
    (bound : ∀ p x y, R p x y → r x t ∧ r y t) :
    ∃ e : C.Universe, ∀ u v, Reads C.mem e u v ↔
      ∃ p : Q.Cond, H p ∧ ∃ x y, R p.val x y ∧ C.eval x = u ∧ C.eval y = v := by
  obtain ⟨p,h⟩ := C.gen.inhabited
  obtain ⟨k,low⟩ := pairNameBox s p.val t
  let F := fun z q => ∃ x y, R q x y ∧ PairName r p.val x y z
  have dp : Formula r F := by
    intro Δ instScope z q hz hq
    unfold F
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (d (.wk (.wk hq)) (.wk .top) .top)
      (pairNameFormula r p.val (.wk .top) .top (.wk (.wk hz)))
  obtain ⟨f,_,hit⟩ := s.pack dp k Q.base
  refine ⟨C.eval f,?_⟩
  intro u v
  constructor
  · rintro ⟨b,m,op⟩
    obtain ⟨z,q,g,l,rfl⟩ := (C.entries b f).mp m
    obtain ⟨_,_,x,y,a,c⟩ := (hit _ _).mp l
    obtain ⟨e,w⟩ := op_unique (c.eval C h) op
    exact ⟨q,g,x,y,a,e,w⟩
  rintro ⟨q,g,x,y,a,rfl,rfl⟩
  obtain ⟨b,c⟩ := bound _ _ _ a
  obtain ⟨z,l,m⟩ := low x y b c
  exact ⟨C.eval z,(C.entries _ f).mpr
    ⟨z,q,g,(hit _ _).mpr ⟨l,q.property,x,y,a,m⟩,rfl⟩,m.eval C h⟩

/-- The middle component of the internal graph acts as a code for a
small old prefix. It need only determine the output when present. -/
theorem shortOfRelation {E : X → Prop} {d h : X}
    (s : Sets r) (low : r a d) (inj : Injects r h b a)
    (range : ∀ y, E y ↔ ∃ x, r x b ∧ Reads r f x y)
    (unique : ∀ p, r p b → ∀ x y, Reads r f p x → Reads r f p y → x = y) :
    Short r d E := by
  obtain ⟨t,e,c⟩ := s.rows.cover f
  have dp : Formula r (Reads r f) := by
    intro Δ instScope x y hx hy
    exact TypedPure.reads (.param f) hx hy
  refine shortOfPrefix (t := t) s low inj dp ?_ unique
  intro y
  apply (range y).trans
  refine ⟨?_,And.right⟩
  rintro ⟨x,m,k⟩
  obtain ⟨p,z,u,v,dbl,q,j⟩ := k
  have hy := c _ (c _ (c _ e _ z) _ ((j v).mpr (.inr rfl))) _ ((q y).mpr (.inr rfl))
  exact ⟨hy,x,m,p,z,u,v,dbl,q,j⟩

#print axioms relationName
#print axioms shortOfRelation
end LTF.CHOICE.Lift
