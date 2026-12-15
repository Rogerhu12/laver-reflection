import LTF.CHOICE.LiftRuleName

/-! The prescribed comparison relation at a coordinate is obtained
from the corresponding pair in the history and a relative formula
for inclusion. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

def TestOrder (r : X → X → Prop) (e : X)
    (R : X → X → X × X → X → Prop) (f i x y : X) :=
  ∃ b g t m, Previous r f i b g ∧ Stock.Trim r i x t ∧ Stock.Default r e x i m ∧
    ∀ n, Reads r y i n → R b g (n,m) t

theorem orderFormula (e : X) {R : X → X → X × X → X → Prop}
    (dp : ∀ {Δ : Type} {d g p : Δ → X} {f : Δ → X × X}, Var id d → Var id g →
      (Stock.duo X).allows f → Var id p → Pure r id (fun z => R (d z) (g z) (f z) (p z))) :
    Four r (TestOrder r e R) := by
  intro Δ f i x y hf hi hx hy
  unfold TestOrder
  apply Pure.ex
  apply Pure.ex
  apply Pure.ex
  apply Pure.ex
  have a := Var.wk (Var.wk (Var.wk (Var.wk hi)))
  have b := Var.wk (Var.wk (Var.wk (Var.wk hx)))
  have c := Var.wk (Var.wk (Var.wk (Var.wk hy)))
  have d := Var.wk (Var.wk (Var.wk (Var.wk hf)))
  apply Pure.both (previousFormula r d a (.wk (.wk (.wk .top))) (.wk (.wk .top)))
  apply Pure.both (Stock.trimFormula r a b (.wk .top))
  apply Pure.both (Stock.defaultFormula r e b a .top)
  apply Pure.all
  apply Pure.imp (Pure.reads (.wk c) (.wk a) .top)
  exact dp (f := fun z => (z.1,z.2.1)) (.wk (.wk (.wk (.wk .top))))
    (.wk (.wk (.wk .top))) ⟨.top,.wk .top⟩ (.wk (.wk .top))

theorem orderCongr {e : X} {R : X → X → X × X → X → Prop} (m : Same r i f g) (x y : X) :
    TestOrder r e R f i x y ↔ TestOrder r e R g i x y := by
  constructor
  · rintro ⟨a,b,t,k,h,u⟩
    exact ⟨a,b,t,k,(m.previous a b).mp h,u⟩
  rintro ⟨a,b,t,k,h,u⟩
  exact ⟨a,b,t,k,(m.previous a b).mpr h,u⟩

def Reports (r : X → X → Prop) (f i : X) (Q : Poset r) :=
  ∀ z, Reads r f i z ↔ OP r Q.base Q.graph z

theorem Reports.same {Q : Poset r} (h : Reports r f i Q) (m : Previous r f i a b) :
    a = Q.base ∧ b = Q.graph := by
  obtain ⟨z,k,o⟩ := m
  exact op_unique o ((h z).mp k)

theorem Reports.get {Q : Poset r} (S : Sets r) (h : Reports r f i Q) :
    Previous r f i Q.base Q.graph := by
  obtain ⟨z,o⟩ := S.rows.op Q.base Q.graph
  exact ⟨z,(h z).mpr o,o⟩

#print axioms orderFormula
end LTF.CHOICE.Lift.Iteration
