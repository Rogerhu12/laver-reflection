import LTF.CHOICE.SelectStage
import LTF.CHOICE.TapeOrbitStep

namespace LTF.CHOICE.Orbit
open G A.Model DESCENT Syntax
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d i : M} (O : Orbit w k d) {A : Recipe} {s t : O.Layer d}

theorem levelRegular (l : lt i d) :
    RankRegular (O.rel d) (O.levelIn l (le_refl _)) := by
  let B := O.layerBase (le_refl d)
  have m := O.levelLimit l (le_refl _)
  exact ⟨m,_,B.stageAt m.1,O.levelStrong l (le_refl _) B⟩

theorem closedUnderHeight (l : lt i d) {j γ b g : O.Layer d}
    (m : O.rel d j (O.levelIn l (le_refl d))) (ord : Ordinal (O.rel d) γ) (v : A.Select (O.rel d) j γ b g) :
    O.rel d γ (O.levelIn l (le_refl d)) := by
  let top := le_refl d
  let B := O.layerBase top
  have e := O.inclusion (le_of_lt l) top
  have o := (O.levelLimit l top).1
  obtain ⟨a,rfl⟩ := (O.layerRange l top B j).mp (Collapse.ordinalLow B o m)
  obtain ⟨u,v',w',_,f,_,_⟩ := v.reflect B e
  have low := (O.layerRange l top B γ).mpr ⟨u,f⟩
  have m := (B.memStage o _).mp low
  rwa [B.rankOrdinal ord] at m

theorem direct (U : Build (O.rel d) s t) (h : A.Log (O.rel d) s t)
    (l : lt i d) (m : O.rel d (O.levelIn l (le_refl d)) t ∨ O.levelIn l (le_refl d) = t) :
    O.rel d (O.levelIn l (le_refl d)) U.D.direct := by
  refine (U.direct _).mpr ⟨m,O.levelRegular l,?_⟩
  intro j a
  have mj : O.rel d j t := by
    rcases m with z|z
    · exact U.F.ord.1 _ z _ a
    rwa [← z]
  obtain ⟨γ,d',ν,K,L,p,b,g,v⟩ := U.total j mj
  have sel := h.select (O.layerBase (le_refl _)) U.F.ord mj v
  exact ⟨γ,d',ν,K,L,p,b,g,v,O.closedUnderHeight l a (h.line mj v).2.1 sel⟩

#print axioms direct
end LTF.CHOICE.Orbit
