import LTF.CHOICE.Scope
import LTF.CHOICE.NameMinimum
import LTF.CHOICE.Power
import LTF.CHOICE.CollapseBase

/-! Foundation is obtained by a dense choice of a minimal potential
member, taking the minimum *before* passing to the generic quotient. -/
namespace LTF.CHOICE.Poset
open G
variable {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  (C : P.Context H)

def Hits (P : Poset r) (z p x : X) :=
  ∃ a, P.Active z p a ∧ P.Equates p x a

def Possible (P : Poset r) (z p x : X) :=
  ∃ q, P.Below q p ∧ P.Hits z q x

def Selected (P : Poset r) (z p : X) :=
  ∃ x, P.Hits z p x ∧ ∀ q y, P.Below q p → P.Active x q y → ¬ P.Hits z q y

theorem hitsDef (P : Poset r) : Formula₃ r P.Hits := by
  intro Γ instScope z p x hz hp hx
  unfold Hits
  apply TypedPure.ex
  exact .both (P.pureActive (.wk hz) (.wk hp) .top)
    (P.pureEquates (.wk hp) (.wk hx) .top)

theorem possibleDef (P : Poset r) (z p : X) : Unary r (P.Possible z p) := by
  intro Γ instScope x hx
  unfold Possible
  apply TypedPure.ex
  exact .both (P.pureBelow .top (.param p)) (P.hitsDef (.param z) .top (.wk hx))

theorem selectedDef (P : Poset r) (z : X) : TypedPure r id (P.Selected z) := by
  unfold Selected
  apply TypedPure.ex
  apply TypedPure.both (P.hitsDef (.param z) (.wk .root) .top)
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (P.pureBelow (.wk .top) (.wk (.wk (.wk .root))))
    (.imp (P.pureActive (.wk (.wk .top)) (.wk .top) .top)
      (.neg (P.hitsDef (.param z) (.wk .top) .top)))

include C in
theorem hitsMono {z x : X} {p q : P.Cond} (m : P.Hits z p.val x)
    (h : P.order.le q p) : P.Hits z q.val x := by
  obtain ⟨a,k,t⟩ := m
  exact ⟨a,k.mono p.property (belowOfLe h),t.weaken C.rows C.sep p.property (belowOfLe h)⟩

include C in
theorem selectedDense (f : Founded r) {z x : X} {p : P.Cond} (m : P.Hits z p.val x) :
    P.order.DenseBelow p (fun q => P.Selected z q.val) := by
  intro q l
  obtain ⟨a,⟨u,i,k⟩,j⟩ := nameMinimum C.rows C.sep f (P.possibleDef z q.val)
    ⟨x,q.val,belowOfLe (P.order.refl q),hitsMono C m l⟩
  refine ⟨⟨u,i.1⟩,i.2,a,k,?_⟩
  rintro v b t ⟨s,_,e,_⟩ g
  exact j b s e ⟨v,t.trans i q.property,g⟩

theorem foundation (f : Founded r) : Founded C.mem := by
  rintro Z ⟨w,h⟩
  obtain ⟨z,rfl⟩ := C.rep Z
  obtain ⟨x,rfl⟩ := C.rep w
  obtain ⟨p,b,k⟩ := (C.activeAt x z).mp h
  obtain ⟨q,l,y,t,o⟩ := C.gen.meets (C.sep _ (P.selectedDef z)) b
    (selectedDense C f (z := z) (x := x) k)
  refine ⟨C.eval y,(C.activeAt _ _).mpr ⟨q,l,t⟩,?_⟩
  intro U m n
  obtain ⟨a,s,g,e,rfl⟩ := (C.entries U y).mp m
  obtain ⟨v,u,d⟩ := (C.activeAt a z).mp n
  obtain ⟨j,_,h₁,h₂,h₃⟩ := C.gen.three l g u
  exact o _ _ (belowOfLe h₁) ⟨s.val,s.property,e,h₂⟩ (hitsMono C (z := z) (x := a) d h₃)

theorem sets (S : Collapse.Sets r) : Collapse.Sets C.mem :=
  ⟨C.allRows S.power,separation C,fun _ _ => C.extensional,foundation C S.foundation,
    C.union,C.power S.power⟩

#print axioms sets
end LTF.CHOICE.Poset
