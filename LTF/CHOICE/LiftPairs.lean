import LTF.CHOICE.Scope
import LTF.CHOICE.LiftLegal

/-! Ordered pairs of evaluated ground names are represented by bounded
names, using one fixed condition of the filter. The pair codes are
purely specified, so the bound can be used in separation. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}

variable {Q : Poset r} {H : Q.Cond → Prop} {x y z : X}

def Duo (r : X → X → Prop) (p x y z : X) :=
  ∃ a b, OP r x p a ∧ OP r y p b ∧ Double r a b z

def PairName (r : X → X → Prop) (p x y z : X) :=
  ∃ a b, Duo r p x x a ∧ Duo r p x y b ∧ Duo r p a b z

theorem duoFormula (r : X → X → Prop) (p : X) : Formula₃ r (Duo r p) := by
  intro Δ instScope x y z hx hy hz
  unfold Duo
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (TypedPure.op (.wk (.wk hx)) (.param p) (.wk .top))
    (.both (TypedPure.op (.wk (.wk hy)) (.param p) .top)
      (TypedPure.double (.wk .top) .top (.wk (.wk hz))))

theorem pairNameFormula (r : X → X → Prop) (p : X) : Formula₃ r (PairName r p) := by
  intro Δ instScope x y z hx hy hz
  unfold PairName
  apply TypedPure.ex
  apply TypedPure.ex
  have d : Formula₃ r (Duo r p) := duoFormula r p
  exact .both (d (.wk (.wk hx)) (.wk (.wk hx)) (.wk .top))
    (.both (d (.wk (.wk hx)) (.wk (.wk hy)) .top) (d (.wk .top) .top (.wk (.wk hz))))

theorem duoBox (s : Sets r) (p t : X) :
    ∃ k, ∀ x y, r x t → r y t → ∃ z, r z k ∧ Duo r p x y z := by
  obtain ⟨a,m,n,c⟩ := s.rows.common p t
  obtain ⟨box,h⟩ := s.rows.box a
  obtain ⟨k,e⟩ := s.power box
  refine ⟨k,?_⟩
  intro x y f g
  obtain ⟨u,i,j⟩ := h x p (c _ n _ f) m
  obtain ⟨v,l,o⟩ := h y p (c _ n _ g) m
  obtain ⟨z,d⟩ := s.rows.two u v
  refine ⟨z,(e _).mpr ?_,u,v,j,o,d⟩
  intro w b
  rcases (d w).mp b with rfl|rfl
  · exact i
  exact l

theorem pairNameBox (s : Sets r) (p t : X) :
    ∃ k, ∀ x y, r x t → r y t → ∃ z, r z k ∧ PairName r p x y z := by
  obtain ⟨a,h⟩ := duoBox s p t
  obtain ⟨k,d⟩ := duoBox s p a
  refine ⟨k,?_⟩
  intro x y f g
  obtain ⟨u,m,n⟩ := h x x f f
  obtain ⟨v,b,c⟩ := h x y f g
  obtain ⟨z,l,t⟩ := d u v m b
  exact ⟨z,l,u,v,n,c,t⟩

theorem Duo.eval (C : Q.Context H) {p : Q.Cond} (g : H p)
    (d : Duo r p.val x y z) : Double C.mem (C.eval x) (C.eval y) (C.eval z) := by
  obtain ⟨a,b,i,j,h⟩ := d
  intro t
  rw [C.entries]
  constructor
  · rintro ⟨v,q,_,⟨w,m,k⟩,rfl⟩
    rcases (h w).mp m with rfl|rfl
    · exact .inl (congrArg C.eval (op_unique k i).1)
    exact .inr (congrArg C.eval (op_unique k j).1)
  rintro (rfl|rfl)
  · exact ⟨x,p,g,⟨a,(h a).mpr (.inl rfl),i⟩,rfl⟩
  exact ⟨y,p,g,⟨b,(h b).mpr (.inr rfl),j⟩,rfl⟩

theorem PairName.eval (C : Q.Context H) {p : Q.Cond} (g : H p)
    (d : PairName r p.val x y z) : OP C.mem (C.eval x) (C.eval y) (C.eval z) := by
  obtain ⟨a,b,i,j,h⟩ := d
  exact ⟨C.eval a,C.eval b,i.eval C g,j.eval C g,h.eval C g⟩

#print axioms PairName.eval
end LTF.CHOICE.Lift
