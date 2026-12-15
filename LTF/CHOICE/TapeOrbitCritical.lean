import LTF.CHOICE.TapeOrbitTrace

namespace LTF.CHOICE.Orbit
open G A.Model DESCENT TOP3.Separator Collapse
variable {M X Z : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d m : M} (O : Orbit w k d)

theorem checkedCritical {t : Z → Z → Prop} {f : O.Layer d → Z} {e V W : Z}
    (I : Initial (O.rel d) t f) (u : (O.model (le_refl d)).NumberOps)
    (h : lt (S m) d) (hi : lt (S (num 0)) d)
    (map : MapsTo t e V W)
    (act : ∀ x y : O.Layer d, w.mem x.val (O.point (S m)) →
      Reads w.mem O.f x.val y.val → Reads t e (f x) (f y)) :
    Scheme.Critical t e (f (O.levelIn h (le_refl d))) (f (u.number m)) := by
  obtain ⟨p,M,value⟩ := O.traceLevel h u
  let c := O.levelIn (lt_trans (zero_lt_succ m) h) (le_refl d)
  let b := O.levelIn hi (le_refl d)
  have small : w.mem c.val (O.point (S m)) := O.ascending (zero_lt_succ m) (le_of_lt h)
  refine ⟨_,_,Arithmetic.sendNext I (u.increase m),oldMap I M,
    ⟨_,f c,Arithmetic.sendEmpty I u.first,I.read_up (value _ (zero_lt_succ m)),
      initialOrdinal I c (O.levelLimit (lt_trans (zero_lt_succ m) h) (le_refl d)).1,?_,?_⟩,?_⟩
  · intro bad
    have moved := act c b small (O.step _ (lt_trans (zero_lt_succ m) h))
    have same : O.point (num 0) = O.point (S (num 0)) :=
      congrArg Subtype.val (I.inject _ _ (single map bad moved))
    have less := O.grows (lt_trans (zero_lt_succ m) h)
    rw [same] at less
    exact O.D.base.ir _ less
  · intro y my
    obtain ⟨x,mx,rfl⟩ := (initialTrace I _ _).mp my
    have l : w.mem x.val (O.point (num 0)) := mx
    apply act x x ((O.limit (le_of_lt h)).1.1 _ small _ l)
    rw [O.beginAt] at l
    exact O.first.fixed _ l
  intro z mz
  obtain ⟨x,mx,rfl⟩ := (initialTrace I _ _).mp mz
  have copy := (O.model (le_refl d)).numberCopy u
    (TOP3.Critical.adjoin (O.layerBase (le_refl d)).rows)
  obtain ⟨i,l,rfl⟩ := (copy.members _ _).mp mx
  have low := lt_succ.mpr (le_of_lt l)
  have next := lt_succ.mpr (succ_le_of_lt l)
  exact ⟨_,_,_,Arithmetic.sendNext I (u.increase i),I.read_up (value i low),
    I.read_up (value _ next),act _ _ (O.ascending low (le_of_lt h)) (O.step _ (lt_trans low h))⟩

#print axioms checkedCritical
end LTF.CHOICE.Orbit
