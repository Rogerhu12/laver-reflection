import LTF.CHOICE.TapeOrbitLayer

namespace LTF.CHOICE.Orbit
open G A.Model DESCENT TOP3.Separator
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d i j : M} (O : Orbit w k d)

theorem layerRestriction (h : lt i d) (g : O.Layer i → O.Layer (S i))
    (elem : Elementary (O.rel i) (O.rel (S i)) g)
    (onGraph : ∀ x, Reads w.mem O.f x.val (g x).val) :
    Collapse.Restricted (O.rel i) (O.rel (S i))
      (O.embed (le_of_lt (lt_succ_self i)) (succ_le_of_lt h)) g := by
  intro V
  have total (x : X) (m : w.mem x V.val) :
      ∃ y, w.mem y (g V).val ∧ Reads w.mem O.f x y := by
    let z : O.Layer i := ⟨x,(O.stageBound (le_of_lt h)).closed _ V.property _ m⟩
    exact ⟨_,(elem.mem z V).mp m,onGraph z⟩
  obtain ⟨u,f,k'⟩ := O.D.base.toSets.collect (Collapse.readFormula w.mem O.f) total
    (fun _ _ _ _ _ _ a b => Collapse.single O.E.maps a b)
  have upper := succ_le_of_lt h
  have inStage := TOP2.assignmentsInStage (O.limit upper) (Scheme.stageIff.mpr (O.stageAt upper))
    (O.nested (le_of_lt (lt_succ_self i)) upper _ V.property) (g V).property
    ((TOP2.mapsTo_iff ..).mp f)
  let U : O.Layer (S i) := ⟨u,inStage⟩
  refine ⟨U,?_⟩
  intro x mx y
  apply (TOP2.RangeCut.Transitive.inside_entry (O.stageBound upper).closed U _ y).trans
  have e := (k' _ _).mpr ⟨mx,(elem.mem x V).mp mx,onGraph x⟩
  exact ⟨fun z => Subtype.ext (Collapse.single f e z),fun t => t ▸ e⟩

theorem criticalStep (h : lt (S (num 0)) d) (B : Base (O.rel (S (num 0))))
    (F : Base (O.rel (S (S (num 0))))) :
    ∃ g, Collapse.Step B F (O.levelIn (lt_succ_self (num 0)) (le_of_lt h))
      (O.embed (le_of_lt (lt_succ_self (S (num 0)))) (succ_le_of_lt h)) g := by
  let p : M := S (num 0)
  have l := lt_succ_self (num 0 : M)
  have high := succ_le_of_lt h
  have a := lt_succ_self p
  have b := le_of_lt a
  let δ := O.levelIn l (le_of_lt h)
  obtain ⟨g,t,q⟩ := O.shift h
  have e : g δ = O.levelIn a high :=
    Subtype.ext (Collapse.single O.E.maps (q δ) (O.step _ (lt_trans l h)))
  refine ⟨g,O.layerInitial b high,O.elem b high,t,O.levelLimit l (le_of_lt h),?_,?_,
    O.levelStrong l (le_of_lt h) B,?_,?_,?_,O.layerRestriction h g t q⟩
  · rw [e]
    exact O.levelLimit a high
  · rw [e]
    exact O.grows (lt_trans l h)
  · rw [e]
    exact O.levelStrong a high F
  · rw [e]
    exact O.layerRange a high F
  intro x m
  change w.mem x.val (B.stage (O.levelIn l (le_of_lt h))).val at m
  rw [O.stageVal l (le_of_lt h) B] at m
  exact Subtype.ext (O.shiftFixed h g q x m)

#print axioms criticalStep
end LTF.CHOICE.Orbit
