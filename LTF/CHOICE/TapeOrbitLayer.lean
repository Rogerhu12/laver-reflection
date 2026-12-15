import LTF.CHOICE.OrbitInclusion
import LTF.CHOICE.TapeStep

namespace LTF.CHOICE.Orbit
open G A.Model DESCENT TOP3.Separator
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d i j : M} (O : Orbit w k d)

def levelIn (l : lt i j) (h : le j d) : O.Layer j :=
  ⟨O.point i,O.D.ordinalBelow (O.limit h).1 (O.stageAt h) (O.ascending l h)⟩

theorem levelLimit (l : lt i j) (h : le j d) :
    Limit (O.rel j) (O.levelIn l h) :=
  TapeModel.Data.limitInside (O.stageBound h).closed _ (O.limit (le_trans (le_of_lt l) h))

theorem stageVal (l : lt i j) (h : le j d) (B : Base (O.rel j)) :
    (B.stage (O.levelIn l h)).val = O.stage i :=
  O.D.base.stageEq (O.limit (le_trans (le_of_lt l) h)).1
    (RankEmbedding.stageOutside (O.stageBound h) (O.levelIn l h) _
      (B.stageAt (O.levelLimit l h).1))

theorem levelStrong (l : lt i j) (h : le j d) (B : Base (O.rel j)) :
    ∀ x, O.rel j x (B.stage (O.levelIn l h)) → Collapse.RegularOn (O.rel j) x (O.levelIn l h) := by
  intro x a
  change w.mem x.val (B.stage (O.levelIn l h)).val at a
  rw [O.stageVal l h B] at a
  exact (RankEmbedding.regularInside (O.limit h) (O.stageAt h) x _).mpr
    (O.bounds (le_trans (le_of_lt l) h) _ a)

theorem layerRange (l : lt i j) (h : le j d) (B : Base (O.rel j)) :
    ∀ x, O.rel j x (B.stage (O.levelIn l h)) ↔
      ∃ y, O.embed (le_of_lt l) h y = x := by
  intro x
  change w.mem x.val (B.stage (O.levelIn l h)).val ↔ _
  rw [O.stageVal l h B]
  exact ⟨fun m => ⟨⟨x.val,m⟩,rfl⟩,fun ⟨y,e⟩ => e ▸ y.property⟩

theorem layerInitial (l : le i j) (h : le j d) :
    Initial (O.rel i) (O.rel j) (O.embed l h) := by
  refine ⟨?_,fun _ _ => Iff.rfl,?_⟩
  · intro x y e
    have u := congrArg (fun z : O.Layer j => z.val) e
    exact Subtype.ext u
  intro a b m
  exact ⟨⟨b.val,(O.stageBound (le_trans l h)).closed _ a.property _ m⟩,rfl⟩

theorem layerCarries (l : le i j) (h : le j d) (P : Poset (O.rel i)) :
    ∃ Q, Collapse.Carries (O.rel i) (O.rel j) (O.embed l h) P Q :=
  ⟨Collapse.oldOrder (O.layerInitial l h) P,O.layerInitial l h,rfl,rfl⟩

#print axioms levelStrong
#print axioms layerRange
end LTF.CHOICE.Orbit
