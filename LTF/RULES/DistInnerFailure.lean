import LTF.RULES.SelfInnerPaths
import LTF.RULES.DistCanonicalChecked
import LTF.RULES.SubstitutionEnv

/-! Self-instantiation inside every binder still does not validate
fresh distribution. An actual membership-route endpoint placed in a
fresh register makes the same negative universal positively readable.
Distribution would transport that decision back to the small original
assignment, where the actual selector cannot witness it. -/
namespace LTF.RULES.DistInnerFailure
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart negCode)
open Tower (names selector)
open DistCanonicalFailure (antecedent left right formula)
variable {M : Type} [Ops M] [IsPA M]

theorem shift : ∃ e v : M,
    Assignment.Admissible (names (num 0)) e ∧
    Assignment.Admissible (names (num 0)) v ∧
    Assignment.Change v (num 6) (num 1) e ∧
    Free.Positive (names (num 0)) (chart selector) antecedent v ∧
    ¬ SelfInner.Positive (names (num 0)) (chart selector) antecedent e := by
  obtain ⟨x,dx,nonord,large⟩ := Chains.large (KFailure.body 4 : M)
  obtain ⟨z,dz,route⟩ := Chains.witness 4 dx
  let e := pair x (num 0)
  have admitted : Assignment.Admissible (names (num 0)) e := Paths.base dx
  obtain ⟨v,next⟩ := Choice.nextExists e (num 6) z
  have valid := Assignment.preserves admitted dz next.1
  have zeroSix : (num 0 : M) ≠ num 6 := by
    intro equal
    have bad : (0 : Nat) = 6 := num_inj.mp equal
    omega
  have old := next.1.2 (num 0) zeroSix x (Assignment.first x _)
  have selected := Tower.available (num 1) (KFailure.body 4) v (num 6) z next.1.1
  obtain ⟨w,inner⟩ := Choice.nextExists v (num 1) z
  have root := inner.1.2 (num 0) (Ne.symm B.HeadCheck.oneNe) x old
  have path := Paths.supply 4 root inner.1.1 nonord dz route
  have negative : Free.Negative (names (num 0)) (chart selector) (Paths.denial 4) v :=
    Free.negativeAll dz selected inner (Free.Intro.deny path)
  have oldSix : Lookup e (num 6) (num 1) := by
    change Lookup (pair x (num 0)) (num 6) (num 1)
    rw [numeral 5]
    exact (Assignment.tail _ _ _ _).mpr (Assignment.nilValue _)
  have back : Assignment.Change v (num 6) (num 1) e :=
    ⟨oldSix,fun j different y hit => (SubstitutionEnv.away next.1 different).mp hit⟩
  refine ⟨e,v,admitted,valid,back,Free.Intro.negate negative,?_⟩
  intro positive
  exact (SelfInnerPaths.noSigns4 dx nonord large).2
    (SelfInner.negativeOfNeg admitted positive)

theorem actual : ∃ v : M, Assignment.Admissible (names (num 0)) v ∧
    ¬ SelfInner.Positive (names (num 0)) (chart selector) formula v := by
  obtain ⟨e,v,_,valid,back,positive,missing⟩ := shift (M := M)
  refine ⟨v,valid,?_⟩
  intro source
  have identity : SelfInner.Positive (names (num 0)) (chart selector) left v :=
    SelfInner.fromPositive ((Free.generalIdentity (num 6) antecedent) v valid)
  have implication := SelfInner.modusPonens valid source identity
  have universal := SelfInner.modusPonens valid implication (SelfInner.fromPositive positive)
  exact missing (SelfInner.instantiate valid universal (Assignment.defaultDomain _) back)

theorem invalid :
    ¬ SelfInner.Valid (names (num 0 : M)) (chart selector)
      (num DistCanonicalChecked.claim.code) := by
  rw [DistCanonicalChecked.claimCode]
  obtain ⟨v,valid,missing⟩ := actual (M := M)
  exact fun source => missing (source v valid)

theorem rejectedPA : PA (.neg (SelfInner.validF selector (.num 0)
    (.num DistCanonicalChecked.claim.code))) := by
  apply I.consequence
  intro N ops pa ρ _
  rw [sat,SelfInner.sat_valid]
  exact invalid

theorem checkedFailure : PA (.and
    (B.prfAt (.num (B.tapeCode DistCanonicalChecked.tape))
      (.num DistCanonicalChecked.claim.code))
    (.neg (SelfInner.validF selector (.num 0)
      (.num DistCanonicalChecked.claim.code)))) :=
  .pair DistCanonicalChecked.oneLine rejectedPA

#print axioms shift
#print axioms actual
#print axioms invalid
#print axioms rejectedPA
#print axioms checkedFailure
end LTF.RULES.DistInnerFailure
