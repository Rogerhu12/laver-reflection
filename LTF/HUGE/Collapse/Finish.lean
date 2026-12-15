import LTF.HUGE.Collapse.Coordinate
import LTF.HUGE.Collapse.Orbit

/-! H(m+2) implies E(m), in any model of the object axioms.
The large-event witnesses, the rank recursion, the Mostowski map
and both satisfaction tables are sets of that very model. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {n w K D o l : X}

namespace Family
variable (F : Family r I U n w K k t D o)
include F

theorem topCurve (p : Next r b n) (v : Reads r K b l) (tr : Traces r K n x) :
    ∃ g, Curve r x t l g := by
  obtain ⟨j,l',t',s',u',v',h⟩ := tr b (stepMem p)
  have eq := F.A.Z.nextEq s' p
  subst j
  have el := F.A.same u' v
  have et := F.A.same v' F.A.last
  subst l' t'
  exact curve (F.A.info v).1 F.S.top h

theorem embedding (Z : ZFC r) (s : Next r a b) (p : Next r b n) : HasEmbedding r a := by
  obtain ⟨l,v,card⟩ := F.A.card b (F.A.extend (stepMem p))
  obtain ⟨L,C⟩ := F.goodTop.catalogue F.A.Z (F.limit F.A.last)
  have h := (F.points.both F.tr F.S.F).both F.drops F.S.F
  obtain ⟨x,_,⟨⟨points,tr⟩,d,dk,cut⟩,M,H,ready⟩ :=
    (h.both (F.coordinates Z C) F.S.F).witness F.S.F
  obtain ⟨g,E⟩ := F.topCurve p v tr
  obtain ⟨e,J,move⟩ := H.inverse E
  have an := F.A.ordN.1 b (stepMem p) a (stepMem s)
  have aw := F.A.inW (F.A.extend an)
  exact ⟨(F.A.omega a).mp aw,w,l,t,F.A.omega,F.limit v,F.limit F.A.last,
    card.2.1,F.A.below (stepMem p) v,H.Z.B.stage l,H.Z.B.stage t,e,
    H.Z.B.stageAt card.1,H.Z.B.stageAt F.S.top,ready.elementary J (Z.coding F.A.omega),
    F.A.critical s p v points tr dk cut E move J.maps⟩

end Family
end LTF.HUGE.Standard.Collapse

namespace LTF.HUGE.Standard

theorem collapseSemantic : ∀ (A : Type) (r : A → A → Prop), ZFC r → ∀ a b c,
    G.Next r a b → G.Next r b c → HasMeasure r c → HasEmbedding r a := by
  intro A r Z a b c s p h
  obtain ⟨I,U,w,K,k,t,D,o,F⟩ := Collapse.family Z h
  exact F.embedding Z s p

#print axioms collapseSemantic
end LTF.HUGE.Standard
