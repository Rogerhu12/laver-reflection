import LTF.CHOICE.CollapseValidBounds

/-! The successor checkpoints are cofinal in the supremum. This
handles both kinds of limit, including a singular supremum. -/
namespace LTF.CHOICE.Syntax.Build.Valid
open LTF.G Lift Lift.Iteration.Segment
variable {X : Type} {r : X → X → Prop} {S t i γ d : X}
  {U : Build r S t} {M : Base r} {G : U.L.Cond → Prop}
  (v : Valid U M)
include v

theorem reaches (lim : Limit r t) (s : Supremum r S t γ) :
    U.F.Reaches M γ := by
  intro μ m
  obtain ⟨i,x,y,mi,e,l⟩ := (s μ).mp m
  have mj := Collapse.Hartogs.succBelow M lim mi
  let a : Sites r U.D.tail := ⟨i,by rw [U.tail]; exact mi⟩
  let b : Sites r U.D.tail := ⟨M.succ i,by rw [U.tail]; exact mj⟩
  exact ⟨b,y,s.covers v.growth M lim.1 _ mj,l,s.earlier v.growth M lim mi e,
    v.checkpoint (a := a) (b := b) (M.next i) e⟩

theorem readyLast (n : Next r i t) (s : Height r S t γ) (J : U.L.Context G) :
    Ready J.mem (J.check M γ) := by
  have mi := (n i).mpr (.inr rfl)
  let a : Sites r U.D.tail := ⟨i,by rw [U.tail]; exact mi⟩
  obtain ⟨x,d,y,k,l,p,b,g,row⟩ := U.total i mi
  have coord : Coordinate r S i x y := ⟨d,k,l,p,b,g,row⟩
  rw [s.last M v.growth U.one n coord]
  have rise := (v.rows a _ _ _ _ _ _ _ _ row).2.2
  exact Frame.readyLast U.limits (U.row a _ _ _ _ _ _ _ _ row) rise n J

theorem readyLimit (lim : Limit r t) (s : Height r S t γ)
    (q : Quota r t γ U.L.base U.L.graph d) (J : U.L.Context G) :
    Ready J.mem (J.eval d) := by
  have sup := s.sup lim.2.1
  have reach := v.reaches lim sup
  have l := sup.limit v.growth M lim
  by_cases reg : RankRegular r γ
  · have same := sup.fixed v.growth M lim reg
    have cut : r γ U.D.direct := by
      rw [← same]
      exact (U.direct t).mpr ⟨.inr rfl,(sup.direct v.growth M lim).mpr reg⟩
    rw [q.fixed M (fun h => h.2 reg)]
    exact reach.direct U.limits J l cut
  have succ := (q.1 ⟨lim,reg⟩).eval M J
    (Collapse.successorOfLimit (J.base M) (J.checkLimit M γ l))
  exact reach.inverse U.limits J l (sup.unbounded v.growth M lim)
    (fun h => reg ((rankStrongIff M).mpr h)) succ

#print axioms reaches
#print axioms readyLast
#print axioms readyLimit
end LTF.CHOICE.Syntax.Build.Valid
