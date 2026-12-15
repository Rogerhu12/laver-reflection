import LTF.CHOICE.Summit
import LTF.CHOICE.LiftMaster

/-! Recover the action on each pair of orders by reflecting their
definitions to the source and then applying the original embedding. -/
namespace LTF.CHOICE
open G A.Model DESCENT Syntax Lift

theorem Syntax.Build.selected {X : Type} {r : X → X → Prop} {s t : X} {A : Recipe}
    (U : Build r s t) (B : Base r) (rich : Rich r) (h : A.Log r s t)
    (i : Sites r U.D.tail) :
    ∃ γ, A.Select r i.val γ (U.F.side i).base (U.F.side i).graph := by
  obtain ⟨γ,d,ν,K,L,p,b,g,f⟩ := U.total i.val (U.site i)
  obtain ⟨rfl,rfl⟩ := U.sideEq B rich h i f
  exact ⟨γ,h.select B U.F.ord (U.site i) f⟩

namespace Orbit.Shift
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d : M} {O : Orbit w k (S d)} (J : O.Shift)
  {A : Recipe} {s t : O.Layer (S d)}
  (U : Build (O.rel (S d)) s t) {a b : Sites (O.rel (S d)) U.D.tail}

theorem action (h : A.Log (O.rel (S d)) s t)
    (height : ∃ z, O.inclTop z = a.val ∧ J.send z = b.val) :
    J.Acts (U.F.side a) (U.F.side b) a.val b.val := by
  let top := le_refl (S d)
  let B := O.layerBase top
  have rich := Lift.rich (O.model top)
  have l := le_of_lt (lt_succ_self d)
  have E : Collapse.TVMap (O.rel d) (O.rel (S d)) O.inclTop := O.inclusion l top
  obtain ⟨γ,a₁⟩ := U.selected B rich h a
  obtain ⟨δ,b₁⟩ := U.selected B rich h b
  obtain ⟨z,u,v⟩ := height
  rw [← u] at a₁
  obtain ⟨c,x,y,p,_,ex,ey⟩ := a₁.reflect B E
  have q := p.move J.tv
  rw [v] at q
  have eq := q.unique B b₁
  exact ⟨O.layerInitial l top,J.tv,J.agree,⟨z,u,v⟩,⟨x,ex,eq.2.1⟩,⟨y,ey,eq.2.2⟩⟩

theorem fixed (v : U.Valid (O.layerBase (le_refl _)))
    (ea : a.val = O.levelIn (lt_succ.mpr (zero_le d)) (le_refl _))
    (da : O.rel (S d) a.val U.D.direct)
    (E : J.Acts (U.F.side a) (U.F.side b) a.val b.val) (p : (U.F.side a).Cond) :
    (E.image p).val = p.val := by
  let B := O.layerBase (le_refl (S d))
  have m : w.mem p.val.val (B.stage a.val).val := v.conditionsLow (a := a) da p
  rw [ea,O.stageVal _ _ B] at m
  change w.mem p.val.val (O.D.base.stage (O.point (num 0))) at m
  rw [O.beginAt] at m
  exact Subtype.ext (Collapse.single O.E.maps (J.onCondition E p) (O.first.smallFixed _ m))

#print axioms fixed
end Orbit.Shift
end LTF.CHOICE
