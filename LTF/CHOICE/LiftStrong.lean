import LTF.CHOICE.LiftAdvance

/-! The simultaneous strong comparisons of the ground iteration.
The induction is on the set of *failed prefix comparisons*. Extension
legality and size are used separately inside the successor argument. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P L : Poset r} {D : Network P} {tail : X}
  {σ : Projection P.order L.order} {j : P.Cond → L.Cond}

namespace Ladder
variable (F : Ladder D tail σ j) {q t : L.Cond} {i : Sites r tail}

variable {S : Base r} {A : Parameters X}

theorem propagate (rules : F.Rules) (mono : ∀ p z, P.order.le z p → L.order.le (j z) (j p))
    (B : Construction D A (σ.down q).val tail q.val) (empty : Apart r (σ.down q).val tail)
    (base : Prepared σ j (σ.down q)) (g : F.Coordinate S A i) (comp : F.Compare q i)
    {p : P.Cond} (req : Requires σ j q t p) : F.Contains i t (j p) := by
  intro H C hit n e x h
  have hp : (F.onto i).project H p :=
    ⟨_,hit,by rw [F.chain i t]; exact req.2.1⟩
  have a : Needed P (D.withGate B.checked).image i.val :=
    ⟨p.val,p.property,(j p).val,n,(F.image p _).mpr rfl,e⟩
  obtain ⟨v,m⟩ := (B.join.domain empty i.property).mpr a
  obtain ⟨bnd⟩ := g.short a
  obtain ⟨u,f,l,k⟩ := bnd.size C
  have inc := F.increasing rules mono C base comp req.1 hit
  have typed := F.typed g C base comp req.1 hit
  have b := B.containsPrefix C empty i.property (F.route i) g.params m
    (g.regular C) inc typed S bnd.fixed l k p hp n ((F.label i p n).mpr e) x h
  exact rules.value i t q req.1 C hit v m x b

theorem simultaneous (rules : F.Rules) (mono : ∀ p z, P.order.le z p → L.order.le (j z) (j p))
    (B : Construction D A (σ.down q).val tail q.val) (empty : Apart r (σ.down q).val tail)
    (base : Prepared σ j (σ.down q)) (g : ∀ i, F.Coordinate S A i) :
    ∀ i, F.Compare q i := by
  apply (modelIndex tail S.foundation).inductionOn _ (F.internal S.toSets q)
  intro i ih t p req
  apply rules.start i t (j p) req.2.2
  intro k l
  exact F.propagate rules mono B empty base (g k) (ih k l) req

theorem strong (rules : F.Rules) (mono : ∀ p z, P.order.le z p → L.order.le (j z) (j p))
    (B : Construction D A (σ.down q).val tail q.val) (empty : Apart r (σ.down q).val tail)
    (base : Prepared σ j (σ.down q)) (g : ∀ i, F.Coordinate S A i)
    (t : L.Cond) (p : P.Cond) (req : Requires σ j q t p) : L.order.le t (j p) := by
  apply rules.finish _ _ req.2.2
  intro i
  exact F.propagate rules mono B empty base (g i)
    (F.simultaneous rules mono B empty base g i) req

theorem aligned (rules : F.Rules) (mono : ∀ p z, P.order.le z p → L.order.le (j z) (j p))
    (B : Construction D A (σ.down q).val tail q.val) (empty : Apart r (σ.down q).val tail)
    (base : Prepared σ j (σ.down q)) (g : ∀ i, F.Coordinate S A i) :
    Aligned σ j q := by
  intro t p tq tp u ut
  have uq := L.order.trans ut tq
  have up := P.order.trans (σ.mono ut) tp
  obtain ⟨s,l,m⟩ := base _ _ (σ.mono uq) up _ (P.order.refl _)
  refine ⟨_,σ.strengthen l,F.strong rules mono B empty base g _ _
    ⟨L.order.trans (σ.strengthen l) uq,?_,?_⟩⟩
  · rw [σ.cut l]
    exact P.order.trans l up
  rw [σ.cut l]
  exact m

end Ladder
#print axioms Ladder.simultaneous
#print axioms Ladder.aligned
end LTF.CHOICE.Lift
