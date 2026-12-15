import LTF.CHOICE.OrbitRead

namespace LTF.CHOICE.Orbit
open G A.Model DESCENT TOP3.Separator Collapse
variable {M X Z : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d m : M} (O : Orbit w k d)

theorem traceLevel (h : lt (S m) d) (u : (O.model (le_refl d)).NumberOps) :
    ∃ f, MapsTo (O.rel d) f (u.number (S m)) (O.levelIn h (le_refl d)) ∧
      ∀ i, ∀ l : lt i (S m), Reads (O.rel d) f (u.number i)
        (O.levelIn (lt_trans l h) (le_refl d)) := by
  let B := O.D.base
  have copy := w.numberCopy k (TOP3.Critical.adjoin B.rows)
  have full (x) (mx : w.mem x (k.number (S m))) :
      ∃ y, w.mem y (O.point (S m)) ∧ Reads w.mem O.u x y := by
    obtain ⟨i,l,rfl⟩ := (copy.members _ _).mp mx
    exact ⟨_,O.ascending l (le_of_lt h),O.value i (le_of_lt (lt_trans l h))⟩
  obtain ⟨f,M,R⟩ := B.toSets.collect (readFormula w.mem O.u) full
    (fun _ _ _ _ _ _ a b => single O.run a b)
  have outer := le_refl d
  have low : w.mem (k.number (S m)) (O.stage d) := by
    rw [O.copied outer u]
    exact (u.number _).property
  have high := (O.levelIn h outer).property
  have mf := TOP2.assignmentsInStage (O.limit outer) (Scheme.stageIff.mpr (O.stageAt outer))
    low high ((TOP2.mapsTo_iff ..).mp M)
  let F : O.Layer d := ⟨f,mf⟩
  have cl := (O.stageBound outer).closed
  refine ⟨F,(TapeModel.Data.mapsInside cl F (u.number (S m)) _).mpr ?_,?_⟩
  · rw [← O.copied outer u]
    exact M
  intro i l
  apply (TOP2.RangeCut.Transitive.inside_entry cl F (u.number i) _).mpr
  rw [← O.copied outer u]
  exact (R _ _).mpr ⟨(copy.order _ _).mpr l,O.ascending l (le_of_lt h),
    O.value _ (le_of_lt (lt_trans l h))⟩

theorem traceNatural (m : M) : w.mem (k.number m) O.D.omega := by
  apply induction_on m (k.containsDef O.D.omega)
  · exact (O.D.natural _).mpr ((TOP3.Critical.natural _).mpr (fun _ z _ => z _ k.first))
  intro n h
  exact (O.D.natural _).mpr ((TOP3.Critical.natural _).mpr (fun t z s =>
    s _ ((TOP3.Critical.natural _).mp ((O.D.natural _).mp h) t z s) _ (k.increase n)))

theorem levelOmega (h : le d d) (x : O.Layer d) :
    O.rel d x (O.omega h) ↔ Arithmetic.Natural (O.rel d) x :=
  (O.D.isNumber x.val).trans (O.D.absoluteNatural _ (O.omega h) (O.limit h) (O.stageAt h)
    (O.bounds h) (O.large h) x).symm

#print axioms traceLevel
end LTF.CHOICE.Orbit
