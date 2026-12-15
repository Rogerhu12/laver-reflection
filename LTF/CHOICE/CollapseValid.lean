import LTF.CHOICE.CollapseBuild
import LTF.CHOICE.Quota
import LTF.CHOICE.CollapseLimitSuccessor

/-! Reading the actual parameters and heights of the computed order.
Even at an inverse limit the new quota dominates the checked
supremum of the earlier targets. -/
namespace LTF.CHOICE.Syntax
open LTF.G Lift
variable {X : Type} {r : X → X → Prop} {S t i j γ ν μ δ : X}

theorem Growth.restrictTo (h : Growth r S t) (sub : G.Sub r i t) : Growth r S i :=
  ⟨fun a m => h.total _ (sub a m),
   fun a x y m => h.law a x y (sub a m),
   fun a b x y u v l m => h.later a b x y u v l (sub b m)⟩

theorem Quota.lower {P : Poset r} {H : P.Cond → Prop} {d : X}
    (q : Quota r i γ P.base P.graph d) (M : Base r) (C : P.Context H)
    (w : Growth r S i) (height : Height r S i γ) (m : r μ γ) :
    C.mem (C.check M μ) (C.eval d) := by
  have low := ((C.initial M).edge _ _).mp m
  by_cases h : Inverse r i γ
  · have lim := (height.sup h.1.2.1).limit w M h.1
    have succ := (q.1 h).eval M C
      (Collapse.successorOfLimit (C.base M) (C.checkLimit M γ lim))
    exact succ.limit.1.1 _ succ.above _ low
  rw [q.fixed M h]
  exact low

namespace Build
variable {U : Build r S t} {M : Base r}

structure Valid (U : Build r S t) (M : Base r) : Prop where
  growth : Growth r S t
  rows : ∀ (a : Sites r U.D.tail) γ d ν k l pool b g,
    Fields r S a.val γ d ν k l pool b g →
      Height r S a.val γ ∧
      Quota r a.val γ (U.F.side a).base (U.F.side a).graph d ∧
      Rise (U.F.side a) M ν d k l pool

theorem below (U : Build r S t) (m : r δ U.D.direct) : G.Sub r δ t := by
  rcases ((U.direct δ).mp m).1 with l|e
  · exact U.F.ord.1 δ l
  rw [e]
  exact fun _ h => h

theorem toTail (U : Build r S t) (m : r δ U.D.direct) : G.Sub r δ U.D.tail := by
  rw [U.tail]
  exact U.below m

theorem certificate (U : Build r S t) (m : r δ U.D.direct) : Direct r S δ :=
  ((U.direct δ).mp m).2

theorem cutGrowth (v : Valid U M) (a : Sites r U.D.tail) : Growth r S a.val :=
  v.growth.restrictTo (U.F.ord.1 _ (U.site a))

theorem inhabited (U : Build r S t) (a : Sites r U.D.tail) : Nonempty (U.F.side a).Cond := by
  obtain ⟨p,_⟩ := U.live
  have off := U.B.geo.apart p
  have extra : Ladder.Extra r p.val U.D.tail p.val :=
    ⟨fun _ k => k,fun _ k => .inl k,fun i l x _ e _ => (off i l x e).elim⟩
  refine ⟨⟨p.val,((U.F.rest a).last.1 _).mpr ⟨⟨_,p.property,extra⟩,?_,
    fun i x l e => (off i l x e).elim⟩⟩⟩
  intro b m
  have ne : ∃ z, r z b := Classical.byContradiction
    (fun n => (U.limits _ m).2.1 (fun z k => n ⟨z,k⟩))
  obtain ⟨z,k⟩ := ne
  exact ⟨z,k,fun i _ l x e => (off i l x e).elim⟩

namespace Valid
variable (v : Valid U M)
include v

theorem boundTarget (m : r δ U.D.direct) (l : r i δ) (e : Coordinate r S i γ ν) :
    r ν δ := by
  have c := U.certificate m
  obtain ⟨j,mj,ij⟩ := c.1.1.2.2 i l
  obtain ⟨x,d,y,k,z,p,b,g,row,mx⟩ := c.2 j mj
  have o : Coordinate r S j x y := ⟨d,k,z,p,b,g,row⟩
  have below := U.below m j mj
  have a := (v.growth.law _ _ _ (U.below m i l) e).2.1.1
  have q := v.growth.later _ _ _ _ _ _ ij below e o
  rcases M.ordLe a (c.1.1.1.down mx) q with eq|lt
  · rwa [eq]
  exact c.1.1.1.1 x mx ν lt

theorem small (m : r δ U.D.direct) (a : Sites r U.D.tail) (ma : r a.val δ) :
    r (U.F.side a).base (M.stage δ) := by
  obtain ⟨γ,d,ν,k,l,p,b,g,row⟩ := U.total a.val (U.site a)
  have e : Coordinate r S a.val γ ν := ⟨d,k,l,p,b,g,row⟩
  have rise := (v.rows a _ _ _ _ _ _ _ _ row).2.2
  exact M.stageMono (U.limits _ m).1 (v.boundTarget m ma e) _ rise.safeData.2

theorem conditionsLow {a : Sites r U.D.tail} (m : r a.val U.D.direct)
    (p : (U.F.side a).Cond) : r p.val (M.stage a.val) := by
  obtain ⟨b,mb,w⟩ := ((U.F.rest a).good p).2.1 _ m
  let j : Sites r U.D.tail := ⟨b,U.toTail m b mb⟩
  have self : Stock.Trim r b p.val p.val := by
    intro z
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    obtain ⟨i,n,l,o⟩ := ((((U.F.rest a).self a.property p) z).mp h).2
    exact ⟨i,n,w i l (U.toTail m i l) n ⟨z,h,o⟩,o⟩
  obtain ⟨q,cut⟩ := (U.F.rest a).trim (Q := U.F.side j) p j.property (U.F.rest j).last
  have eq : q.val = p.val := cut.unique U.B.sets self
  rw [← eq]
  exact M.stageClosed (U.limits _ m).1 _ (v.small m j mb) _ q.property

end Valid
end Build
#print axioms Quota.lower
#print axioms Build.Valid.small
#print axioms Build.inhabited
#print axioms Build.Valid.conditionsLow
end LTF.CHOICE.Syntax
