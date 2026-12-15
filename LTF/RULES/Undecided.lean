import LTF.RULES.Paths

/-! Concrete undecided universal leaves for the unchanged bottom selector. -/
namespace LTF.RULES.Paths
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (Lookup atom)
open LTF.H6.Choice (chart)
open LTF.H6.Tower (names selector)
open LTF.H6.Chains (NonOrd Route)

variable {M : Type} [Ops M]
def denial (n : Nat) : M := atom 4 (num 1) (KFailure.body n)

variable [IsPA M] {x : M}

theorem base (dx : Names.domain x (num 0)) :
    Assignment.Admissible (names (num 0)) (pair x (num 0)) := by
  intro i y hy
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · rw [Diagonal.unique hy (Assignment.first _ _)]
    exact dx
  · rw [Assignment.tail] at hy
    rw [Diagonal.unique hy (Assignment.nilValue _)]
    exact Assignment.defaultDomain _

theorem noPositive (n : Nat) (dx : Names.domain x (num 0)) (a : NonOrd x) :
    ¬ Free.Positive (names (num 0)) (chart selector)
      (denial n) (pair x (num 0)) := by
  intro yes
  obtain ⟨z,dz,route⟩ := Chains.witness n dx
  obtain ⟨v,hv⟩ := Choice.nextExists (pair x (num 0)) (num 1) z
  have old := hv.1.2 (num 0) (Ne.symm B.HeadCheck.oneNe) x (Assignment.first x _)
  have positive := supply n old hv.1.1 a dz route
  have negative := Free.negativeOfNeg (Free.positiveInstance yes dz hv)
  exact Free.exclude positive negative

theorem noSigns4 (dx : Names.domain x (num 0)) (a : NonOrd x)
    (large : lt (KFailure.body 4) x) :
    (¬ Free.Positive (names (num 0)) (chart selector)
      (denial 4) (pair x (num 0))) ∧
    (¬ Free.Negative (names (num 0)) (chart selector)
      (denial 4) (pair x (num 0))) := by
  refine ⟨noPositive 4 dx a,?_⟩
  intro no
  obtain ⟨z,dz,allowed,v,hv,bad⟩ := Free.selectorCounter no
  have old := hv.1.2 (num 0) (Ne.symm B.HeadCheck.oneNe) x (Assignment.first x _)
  have route := read 4 old hv.1.1 (Free.positiveOfNeg bad)
  have low := ((Tower.eligible (num 1) (KFailure.body 4) (pair x (num 0)) z).mp allowed).1
  exact lt_asymm low (Chains.outgrows 2 (KFailure.body 4) a dz route large)

#print axioms base
#print axioms noPositive
#print axioms noSigns4
end LTF.RULES.Paths
