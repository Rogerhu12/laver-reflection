import LTF.CHOICE.CrownMaster

/-! Arithmetic conservativity of adjoining choice to the finite
critical-sequence theory, in the arithmetization of the interface.

* `forwardAt` in the module `OrbitRead`
  starts with a proof of code `m` in an arbitrary PA model and a Henkin
  model rejecting the conclusion in the old theory. Its orbit runs
  through index `m + 4`. The construction below is uniform in the
  conclusion and the arithmetic translation trace.
* `Orbit.principle` and `Syntax.Recipe.assemble` supply the definable
  iteration in the top ground segment. The terminal cut, at index
  `m + 3`, lies above the two endpoints of the lift.
* `Orbit.lastMaster` uses definable induction in the arithmetic model
  to align conditions up to index `m + 1`. `Orbit.construct` obtains
  the filter, lifts between the two endpoints, and restricts the
  extension to the terminal segment satisfying choice.
* `readback` and `Orbit.compareLayer` transfer truth back through
  both comparisons. `Tape.equivAr` includes the reverse implication
  on proofs and closes the two directions in PA. -/
namespace LTF.CHOICE
open G A.Model DESCENT Syntax Lift

theorem Orbit.realize {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
    {m : M} (O : Orbit w k (topIndex m)) {s : O.Layer (topIndex m)}
    (U : Build (O.rel (topIndex m)) s O.summit)
    {A : Recipe} (h : A.Log (O.rel (topIndex m)) s O.summit)
    (J : O.Shift) (v : U.Valid (O.layerBase (le_refl _))) :
    Realized (O.model (le_refl _)) m := by
  let top := le_refl (topIndex m)
  let B := O.layerBase top
  have l := le_refl (S m)
  let a := O.siteAt U (Orbit.lower l)
  let b := O.siteAt U (Orbit.higher l)
  have E := O.actsAt U h J l
  have dt := O.summitDirect U h
  have small := U.smallGraph B (Lift.rich (O.model top)) h dt a (U.site a)
  exact O.construct U B v a b rfl rfl (O.sitesRise U l)
    (O.siteDirect U h (Orbit.lower l)) (O.siteDirect U h (Orbit.higher l)) dt small
    (J.moved E.carrier) (J.moved E.order) E.image (J.onCondition E)
    (O.lastMaster U h J v)

theorem construction : Construction := by
  intro M X ops pa w k m O
  obtain ⟨A⟩ := Syntax.recipe
  let top := le_refl (topIndex m)
  have u := O.principle (topHigh m) top A.ready A.jump
  have o := (O.levelLimit (lt_succ_self (S (S (S m)))) top).1
  obtain ⟨s,U,h,v⟩ := A.assemble (O.layerBase top) (O.layerInf top)
    (Lift.rich (O.model top)) u o
  obtain ⟨J⟩ := O.shiftExists
  exact O.realize U h J v

theorem arithmetic :
    Laver.Arith.PA (Transfer.EquivAr Transfer.prfPlus LaverReflection.prfTE) :=
  ofConstruction construction

#print axioms arithmetic
end LTF.CHOICE
