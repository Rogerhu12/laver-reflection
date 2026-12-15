import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseSupremum
import LTF.CHOICE.LiftRegularLimit

/-! Regularity of the supremum excludes a short indexing ordinal.
For each fixed index, even several possible rows are bounded by
any single later row, so no choice of rows is used. -/
namespace LTF.CHOICE.Syntax
open LTF.G
variable {X : Type} {r : X → X → Prop} {S t μ i j γ ν γ' ν' : X} {a b c d : Nat}

theorem RankRegular.strong (u : RankRegular r μ) (B : Base r) : Lift.StrongAt B μ := by
  obtain ⟨l,V,e,m⟩ := u
  rw [B.stageEq l.1 e] at m
  exact ⟨l,m⟩

theorem rankStrongIff (B : Base r) : RankRegular r μ ↔ Lift.StrongAt B μ :=
  ⟨fun h => h.strong B,fun h => ⟨h.1,_,B.stageAt h.1.1,h.2⟩⟩

namespace Supremum
variable (s : Supremum r S t μ) (h : Growth r S t)
include s h

theorem unbounded (B : Base r) (lim : Limit r t) : Lift.UnboundedStrong B μ := by
  intro x m
  obtain ⟨i,a,b,k,e,l⟩ := (s x).mp m
  exact ⟨b,s.earlier h B lim k e,l,(h.law _ _ _ k e).2.strong B⟩

theorem fixed (B : Base r) (lim : Limit r t) (reg : RankRegular r μ) : t = μ := by
  have ord := reg.1.1
  rcases B.ordLe lim.1 ord (s.covers h B lim.1) with e|m
  · exact e
  have low : r t (B.stage μ) := by
    apply (B.memStage ord _).mpr
    rwa [B.rankOrdinal lim.1]
  have q := (reg.strong B).2 t low
  let R := fun i x => ∃ a b, Coordinate r S i a b ∧ r x b
  have dp : Collapse.Formula r R := by
    intro Γ instScope i x hi hx
    unfold R
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (coordinatePure S (.wk (.wk hi)) (.wk .top) .top) (.mem (.wk (.wk hx)) .top)
  have point (i) (mi : r i t) : ∃ z, r z μ ∧ Collapse.Bounds r R i z := by
    obtain ⟨j,mj,l⟩ := lim.2.2 i mi
    obtain ⟨a,b,k⟩ := h.total j mj
    refine ⟨a,(s a).mpr ⟨j,a,b,mj,k,(h.law _ _ _ mj k).1⟩,?_⟩
    rintro x ⟨c,d,p,t⟩
    exact h.later _ _ _ _ _ _ l mj p k x t
  obtain ⟨v,mv,bound⟩ := q.sections B.toSets ord dp point
  obtain ⟨i,a,b,k,p,t⟩ := (s v).mp mv
  exact (B.ir v (bound i k v ⟨a,b,p,t⟩)).elim

end Supremum
#print axioms Supremum.fixed
end LTF.CHOICE.Syntax
