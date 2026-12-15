import LTF.CHOICE.LiftRun

/-! Constructing the stock from the pair (carrier, order) at an
earlier stage of the same history. The previous carrier is used in
the rectangle bound, so a global set of names is not assumed. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

def Previous (r : X → X → Prop) (f i b g : X) :=
  ∃ z, Reads r f i z ∧ OP r b g z

theorem previousFormula (r : X → X → Prop) : Four r (Previous r) := by
  intro Δ f i b g hf hi hb hg
  unfold Previous
  apply Pure.ex
  exact .both (Pure.reads (.wk hf) (.wk hi) .top) (Pure.op (.wk hb) (.wk hg) .top)

theorem Same.previous (m : Same r i f g) (a b : X) :
    Previous r f i a b ↔ Previous r g i a b :=
  ⟨fun ⟨z,k,o⟩ => ⟨z,(m z).mp k,o⟩,fun ⟨z,k,o⟩ => ⟨z,(m z).mpr k,o⟩⟩

def TestName (r : X → X → Prop) (A : Parameters X) (levels : X)
    (R : X → X → Quad X → Prop) (f i n : X) :=
  ∃ b g d k l t, Previous r f i b g ∧ Reads r A.sizes i d ∧ Reads r A.keys i k ∧
    Reads r A.allowed i l ∧ Reads r levels i t ∧ Ladder.Level r t b n ∧ R b g (n,l,k,d)

theorem levelFormula (r : X → X → Prop) : Formula₃ r (Ladder.Level r) := by
  intro Δ t b n ht hb hn
  unfold Ladder.Level
  apply Pure.all
  apply Pure.imp (.mem .top (.wk hn))
  apply Pure.ex
  apply Pure.ex
  exact .both (.mem (.wk .top) (.wk (.wk (.wk ht))))
    (.both (.mem .top (.wk (.wk (.wk hb)))) (Pure.op (.wk .top) .top (.wk (.wk .top))))

theorem nameFormula (A : Parameters X) (levels : X) {R : X → X → Quad X → Prop}
    (dp : ∀ {Δ : Type} {d g : Δ → X} {f : Δ → Quad X}, Var id d → Var id g →
      (quad X).allows f → Pure r id (fun e => R (d e) (g e) (f e))) :
    Formula₃ r (TestName r A levels R) := by
  intro Δ f i n hf hi hn
  unfold TestName
  apply Pure.ex
  apply Pure.ex
  apply Pure.ex
  apply Pure.ex
  apply Pure.ex
  apply Pure.ex
  have j := Var.wk (Var.wk (Var.wk (Var.wk (Var.wk (Var.wk hi)))))
  have v := Var.wk (Var.wk (Var.wk (Var.wk (Var.wk (Var.wk hn)))))
  have a := Var.wk (Var.wk (Var.wk (Var.wk (Var.wk (Var.wk hf)))))
  have b : Var (id : X → X) (fun z : X × X × X × X × X × X × Δ => z.2.2.2.2.2.1) :=
    .wk (.wk (.wk (.wk (.wk .top))))
  have g : Var (id : X → X) (fun z : X × X × X × X × X × X × Δ => z.2.2.2.2.1) :=
    .wk (.wk (.wk (.wk .top)))
  apply Pure.both (previousFormula r a j b g)
  apply Pure.both (Pure.reads (.param A.sizes) j (.wk (.wk (.wk .top))))
  apply Pure.both (Pure.reads (.param A.keys) j (.wk (.wk .top)))
  apply Pure.both (Pure.reads (.param A.allowed) j (.wk .top))
  apply Pure.both (Pure.reads (.param levels) j .top)
  apply Pure.both (levelFormula r .top b v)
  exact dp (f := fun z => (n z.2.2.2.2.2.2,z.2.1,z.2.2.1,z.2.2.2.1)) b g
    ⟨v,.wk .top,.wk (.wk .top),.wk (.wk (.wk .top))⟩

variable {A : Parameters X} {levels : X} {R : X → X → Quad X → Prop}

theorem namesCongr (m : Same r i f g) (n : X) :
    TestName r A levels R f i n ↔ TestName r A levels R g i n := by
  constructor
  · rintro ⟨a,b,d,k,l,t,h,u⟩
    exact ⟨a,b,d,k,l,t,(m.previous a b).mp h,u⟩
  rintro ⟨a,b,d,k,l,t,h,u⟩
  exact ⟨a,b,d,k,l,t,(m.previous a b).mpr h,u⟩

private theorem right {z x y : X} (cl : Closed r t) (e : r z t)
    (m : Reads r z x y) : r y t := by
  obtain ⟨a,j,u,v,_,d,z⟩ := m
  exact cl _ (cl _ (cl _ e _ j) _ ((z v).mpr (.inr rfl))) _ ((d y).mpr (.inr rfl))

theorem namesBound (S : Sets r) (f : X) : ∃ u, ∀ i n, TestName r A levels R f i n → r n u := by
  obtain ⟨t,h,k,cl⟩ := S.rows.common f levels
  obtain ⟨box,m⟩ := S.rows.box t
  obtain ⟨u,w⟩ := S.power box
  refine ⟨u,?_⟩
  rintro i n ⟨b,g,_,_,_,a,⟨z,e,v,q,d,_,s⟩,_,_,_,l,L,_⟩
  have mb := cl _ (cl _ (right cl h e) _ ((s v).mpr (.inl rfl))) _ ((d b).mpr (.inl rfl))
  apply (w n).mpr
  intro y j
  obtain ⟨x,p,mx,mp,o⟩ := L y j
  obtain ⟨y',my,o'⟩ := m x p (cl _ (right cl k l) _ mx) (cl _ mb _ mp)
  rwa [S.pairEq o o']

#print axioms namesBound
end LTF.CHOICE.Lift.Iteration
