import LTF.CHOICE.Scope
import LTF.CHOICE.LiftForce

/-! The stock of eligible names at a coordinate is bounded by the
power set of a rectangle and tests legality at the top condition.
The pure test is independent of both the stage and its poset. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {A : Parameters X}
  {tail levels direct d k l n : X}

namespace Stock

def Fits (D : Network P) (levels i n : X) :=
  ∃ t b, Reads r levels i t ∧ Reads r D.bases i b ∧ Ladder.Level r t b n

theorem fitsFormula (D : Network P) (levels : X) : Formula r (Fits D levels) := by
  intro Δ instScope i n hi hn
  unfold Fits Ladder.Level
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.both (TypedPure.reads (.param levels) (.wk (.wk hi)) (.wk .top))
  apply TypedPure.both (TypedPure.reads (.param D.bases) (.wk (.wk hi)) .top)
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk (.wk (.wk hn))))
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (.mem (.wk .top) (.wk (.wk (.wk (.wk .top)))))
    (.both (.mem .top (.wk (.wk (.wk .top)))) (TypedPure.op (.wk .top) .top (.wk (.wk .top))))

private theorem right {z x y : X} (cl : Closed r t) (e : r z t)
    (m : Reads r z x y) : r y t := by
  obtain ⟨a,j,u,v,_,d,z⟩ := m
  exact cl _ (cl _ (cl _ e _ j) _ ((z v).mpr (.inr rfl))) _ ((d y).mpr (.inr rfl))

theorem bound (S : Sets r) (D : Network P) (levels : X) :
    ∃ u, ∀ i n, Fits D levels i n → r n u := by
  obtain ⟨t,ml,mb,cl⟩ := S.rows.common levels D.bases
  obtain ⟨box,k⟩ := S.rows.box t
  obtain ⟨u,h⟩ := S.power box
  refine ⟨u,?_⟩
  rintro i n ⟨a,b,l,m,g⟩
  apply (h n).mpr
  intro z mz
  obtain ⟨x,p,ex,ep,o⟩ := g z mz
  obtain ⟨v,f,e⟩ := k x p (cl _ (right cl ml l) _ ex) (cl _ (right cl mb m) _ ep)
  rwa [S.pairEq o e]

def Test (D : Network P) (A : Parameters X) (R : X → X → Quad X → Prop) (i n : X) :=
  ∃ b g d k l, Reads r D.bases i b ∧ Reads r D.orders i g ∧ Reads r A.sizes i d ∧
    Reads r A.keys i k ∧ Reads r A.allowed i l ∧ R b g (n,l,k,d)

theorem testFormula (D : Network P) (A : Parameters X) {R : X → X → Quad X → Prop}
    (dp : ∀ {Δ : Type} [Scope X Δ] {d g : Δ → X} {f : Δ → Quad X}, SlotVar id d → SlotVar id g →
      (quad X).allows f → TypedPure r id (fun e => R (d e) (g e) (f e))) :
    Formula r (Test D A R) := by
  intro Δ instScope i n hi hn
  unfold Test
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  have j := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk hi))))
  have v := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk hn))))
  have b : SlotVar (id : X → X) (fun z : X × X × X × X × X × Δ => z.2.2.2.2.1) :=
    .wk (.wk (.wk (.wk .top)))
  have g : SlotVar (id : X → X) (fun z : X × X × X × X × X × Δ => z.2.2.2.1) :=
    .wk (.wk (.wk .top))
  refine .both (TypedPure.reads (.param D.bases) j b)
    (.both (TypedPure.reads (.param D.orders) j g)
      (.both (TypedPure.reads (.param A.sizes) j (.wk (.wk .top)))
        (.both (TypedPure.reads (.param A.keys) j (.wk .top))
          (.both (TypedPure.reads (.param A.allowed) j .top) ?_))))
  exact dp (Δ := X × X × X × X × X × Δ) (f := fun z : X × X × X × X × X × Δ => (n z.2.2.2.2.2,z.1,z.2.1,z.2.2.1)) b g
    ⟨v,.top,.wk .top,.wk (.wk .top)⟩

end Stock
#print axioms Stock.bound
end LTF.CHOICE.Lift
