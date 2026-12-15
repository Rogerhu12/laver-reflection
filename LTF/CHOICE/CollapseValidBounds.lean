import LTF.CHOICE.CollapseValid
import LTF.CHOICE.LiftRiseEnd
import LTF.CHOICE.LiftEndpoints

/-! A uniformly bounded tail starts at every computed quota.
Successor sites give the regularity and dependent choice checkpoints. -/
namespace LTF.CHOICE.Syntax.Build.Valid
open LTF.G Lift Lift.Iteration.Segment
variable {X : Type} {r : X → X → Prop} {S t i γ ν μ δ : X}
  {U : Build r S t} {M : Base r} {a b : Sites r U.D.tail}
  (v : Valid U M)
include v

theorem above (e : Coordinate r S a.val γ ν) (m : r μ γ)
    {j : Sites r U.D.tail} {x y : X} (n : ¬ r j.val a.val)
    (o : Coordinate r S j.val x y) : r μ x := by
  rcases U.F.ord.2.2 a.val j.val (U.site a) (U.site j) with eq|lt|lt
  · rw [eq] at e
    obtain ⟨_,_,_,_,_,_,p⟩ := e
    obtain ⟨_,_,_,_,_,_,q⟩ := o
    rwa [(p.unique q (U.one _ (U.site j))).1] at m
  · obtain ⟨u,h⟩ := v.growth.law _ _ _ (U.site a) e
    exact v.growth.later _ _ _ _ _ _ lt (U.site j) e o _ (h.1.1.1 _ u _ m)
  exact (n lt).elim

theorem bounds (e : Coordinate r S a.val γ ν) (m : r μ γ) :
    U.F.Bounds M a μ := by
  obtain ⟨u,h⟩ := v.growth.law _ _ _ (U.site a) e
  refine ⟨(h.1.1.down u).down m,?_,?_⟩
  · intro δ direct l
    have strong := (U.certificate direct).1.strong M
    have low := strong.1.1.1 _ (v.boundTarget direct l e) μ (h.1.1.1 _ u _ m)
    exact ⟨strong.2 _ (v.small direct a l),strong.2 μ (Collapse.ordinalLow M strong.1.1 low)⟩
  intro j n
  obtain ⟨x,d,y,k,l,p,b,g,row⟩ := U.total _ (U.site j)
  have o : Coordinate r S j.val x y := ⟨d,k,l,p,b,g,row⟩
  have data := U.row j _ _ _ _ _ _ _ _ row
  obtain ⟨height,q,rise⟩ := v.rows j _ _ _ _ _ _ _ _ row
  have low := v.above (a := a) e m (j := j) n o
  exact ⟨⟨d,k,l,p,data.params,data.names,fun C => (rise.ready C).1.1,
    fun C => q.lower M C (Build.cutGrowth v j) height low⟩⟩

theorem checkpoint (next : Next r a.val b.val) (e : Coordinate r S a.val γ ν) :
    U.F.Checkpoint M b ν := by
  have ab := (next _).mpr (.inr rfl)
  refine ⟨(v.growth.law _ _ _ (U.site a) e).2.1.1,?_,?_⟩
  · intro μ m
    obtain ⟨x,y,o⟩ := v.growth.total _ (U.site b)
    exact v.bounds (a := b) o (v.growth.later _ _ _ _ _ _ ab (U.site b) e o _ m)
  intro H C
  obtain ⟨d,k,l,p,c,g,row⟩ := e
  have rise := (v.rows a _ _ _ _ _ _ _ _ row).2.2
  exact Frame.readyNext (a := a) (b := b) U.limits (U.row a _ _ _ _ _ _ _ _ row) rise next C

#print axioms bounds
#print axioms checkpoint
end LTF.CHOICE.Syntax.Build.Valid
