import LTF.CHOICE.CollapseReaches
import LTF.CHOICE.CollapseStabilized
import LTF.CHOICE.CollapseFrameEnd

/-! At every direct cut, a successor and its immediate successor
give the required collapse and the recovery of all shorter sequences.
This works equally for an interior cut and for the final stage. -/
namespace LTF.CHOICE.Syntax.Build.Valid
open LTF.G Lift Lift.Iteration.Segment
variable {X : Type} {r : X → X → Prop} {S t δ : X}
  {U : Build r S t} {M : Base r} {G : U.L.Cond → Prop}
  (v : Valid U M)
include v

theorem rounds (m : r δ U.D.direct) (J : U.L.Context G) :
    U.F.Rounds U.limits M J δ := by
  have strong := (U.certificate m).1.strong M
  refine ⟨strong.1,strong.2,v.small m,?_⟩
  intro a ma
  have mb := Collapse.Hartogs.succBelow M strong.1 ma
  have mc := Collapse.Hartogs.succBelow M strong.1 mb
  let b : Sites r U.D.tail := ⟨M.succ a,U.toTail m _ mb⟩
  let c : Sites r U.D.tail := ⟨M.succ (M.succ a),U.toTail m _ mc⟩
  obtain ⟨γ,d,ν,k,l,p,x,g,row⟩ := U.total b.val (U.site b)
  have e : Coordinate r S b.val γ ν := ⟨d,k,l,p,x,g,row⟩
  have low := v.boundTarget m mb e
  have an : r a ν := v.growth.index M U.F.ord (U.site b) e a (M.step a) |>
    fun h => (v.growth.law _ _ _ (U.site b) e).2.1.1.1 γ
      (v.growth.law _ _ _ (U.site b) e).1 a h
  have n : Next r b.val c.val := M.next b.val
  refine ⟨b,c,M.step a,mb,mc,γ,ν,ν,an,low,an,low,
    (v.growth.law _ _ _ (U.site b) e).1,?_,?_⟩
  · have check := v.checkpoint (a := b) (b := c) n e
    exact U.F.shortAt U.limits M J check.bounds check.ord
      (check.step (U.F.atContext U.limits M J c)).2
  obtain ⟨_,q,rise⟩ := v.rows b _ _ _ _ _ _ _ _ row
  have fixed := q.fixed M (fun inv => nextNotLimit M (M.next a) inv.1)
  exact Frame.coversNext (a := b) (b := c) U.limits
    (U.row b _ _ _ _ _ _ _ _ row) rise n J fixed

#print axioms rounds
end LTF.CHOICE.Syntax.Build.Valid
