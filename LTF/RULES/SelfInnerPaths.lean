import LTF.RULES.SelfInnerCounter
import LTF.RULES.SelfInnerAtoms
import LTF.RULES.SelfInnerInversion
import LTF.RULES.Undecided

/-! The actual path obstruction persists after adding self-laws inside
every binder. Counterexamples may use any actual Change spelling. -/
namespace LTF.RULES.SelfInnerPaths
open LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart negCode)
open Tower (names selector)
open Chains (NonOrd Route)
variable {M : Type} [Ops M] [IsPA M] {e i x z : M}

private theorem nextNe (i : M) : i ≠ S i := by
  intro equal
  have low := lt_succ_self i
  rw [← equal] at low
  exact lt_irrefl _ low

theorem read (n : Nat)
    (admitted : Assignment.Admissible (names (num 0)) e)
    (hx : Lookup e (num 0) x) (hz : Lookup e i z)
    (positive : SelfInner.Positive (names (num 0)) (chart selector)
      (KFailure.path n i) e) : Route n x z := by
  induction n generalizing e i z with
  | zero => exact (SelfInner.membership admitted hx hz).1.mp positive
  | succ n ih =>
    obtain ⟨u,du,_,v,step,bad⟩ := SelfInner.counterChange admitted
      (SelfInner.negativeOfNeg admitted positive)
    have valid := Assignment.preserves admitted du step
    have parts := SelfInner.sides valid bad
    have edge := (SelfInner.membership valid step.1
      (step.2 i (nextNe i) z hz)).1.mp parts.1
    have old := step.2 (num 0) (Ne.symm (succ_ne_zero i)) x hx
    exact ⟨u,du,ih valid old step.1 (SelfInner.positiveOfNeg valid parts.2),edge⟩

theorem noPositive (n : Nat) (dx : Names.domain x (num 0)) (nonord : NonOrd x) :
    ¬ SelfInner.Positive (names (num 0)) (chart selector)
      (Paths.denial n) (pair x (num 0)) := by
  intro source
  obtain ⟨z,dz,route⟩ := Chains.witness n dx
  obtain ⟨v,next⟩ := Choice.nextExists (pair x (num 0)) (num 1) z
  have old := next.1.2 (num 0) (Ne.symm B.HeadCheck.oneNe) x (Assignment.first x _)
  have admitted := Assignment.preserves (Paths.base dx) dz next.1
  have positive := SelfInner.fromPositive (Paths.supply n old next.1.1 nonord dz route)
  have negative := SelfInner.negativeOfNeg admitted
    (SelfInner.positiveInstance (Paths.base dx) source dz next)
  exact SelfInner.exclude admitted positive negative

theorem noSigns4 (dx : Names.domain x (num 0)) (nonord : NonOrd x)
    (large : lt (KFailure.body 4) x) :
    (¬ SelfInner.Positive (names (num 0)) (chart selector)
      (Paths.denial 4) (pair x (num 0))) ∧
    (¬ SelfInner.Negative (names (num 0)) (chart selector)
      (Paths.denial 4) (pair x (num 0))) := by
  refine ⟨noPositive 4 dx nonord,?_⟩
  intro source
  obtain ⟨z,dz,allowed,v,step,bad⟩ := SelfInner.counterChange (Paths.base dx) source
  have admitted := Assignment.preserves (Paths.base dx) dz step
  have old := step.2 (num 0) (Ne.symm B.HeadCheck.oneNe) x (Assignment.first x _)
  have route := read 4 admitted old step.1 (SelfInner.positiveOfNeg admitted bad)
  have low := ((Tower.eligible (num 1) (KFailure.body 4) (pair x (num 0)) z).mp allowed).1
  exact lt_asymm low (Chains.outgrows 2 (KFailure.body 4) nonord dz route large)

#print axioms read
#print axioms noPositive
#print axioms noSigns4
end LTF.RULES.SelfInnerPaths
