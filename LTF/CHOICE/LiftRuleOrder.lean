import LTF.CHOICE.Scope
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
    (dp : ∀ {Δ : Type} [Scope X Δ] {d g p : Δ → X} {f : Δ → X × X}, SlotVar id d → SlotVar id g →
      (Stock.duo X).allows f → SlotVar id p → TypedPure r id (fun z => R (d z) (g z) (f z) (p z))) :
    Four r (TestOrder r e R) := by
  intro Δ instScope f i x y hf hi hx hy
  unfold TestOrder
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  have a := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk hi)))
  have b := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk hx)))
  have c := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk hy)))
  have d := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk hf)))
  apply TypedPure.both (previousFormula r d a (.wk (.wk (.wk .top))) (.wk (.wk .top)))
  apply TypedPure.both (Stock.trimFormula r a b (.wk .top))
  apply TypedPure.both (Stock.defaultFormula r e b a .top)
  apply TypedPure.all
  apply TypedPure.imp (TypedPure.reads (.wk c) (.wk a) .top)
  exact dp (Δ := X × X × X × X × X × Δ) (f := fun z : X × X × X × X × X × Δ => (z.1,z.2.1)) (.wk (.wk (.wk (.wk .top))))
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

theorem inherited {e : X} {R : X → X → X × X → X → Prop}
    (S : Sets r) (m : ∀ u, r u g → r u k) (l : r g k)
    (cx : Stock.Trim r k x u) (cy : Stock.Trim r k y v)
    (h : TestOrder r e R f g x y) : TestOrder r e R f g u v := by
  obtain ⟨a,b,t,n,p,c,d,w⟩ := h
  obtain ⟨s,j⟩ := Stock.trim S g u
  have eq := (cx.comp j m).unique S c
  subst s
  refine ⟨a,b,t,n,p,j,?_,fun z h' => w z (cy.read.mp h').2⟩
  rcases d with y'|⟨z,h'⟩
  · exact .inl (cx.read.mpr ⟨l,y'⟩)
  exact .inr ⟨z,fun b' y' => h' b' (cx.read.mp y').2⟩

def Hereditary (D : Policy P) :=
  ∀ {f g k x y u v : X}, (∀ a, r a g → r a k) → r g k →
    Stock.Trim r k x u → Stock.Trim r k y v → D.compare f g x y → D.compare f g u v

#print axioms orderFormula
end LTF.CHOICE.Lift.Iteration
