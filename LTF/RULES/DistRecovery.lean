import LTF.RULES.DistCompletion
import LTF.RULES.DistConstraints

/-!
# Enlarging the source challenge for the actual obstruction family

The conflict uses e=pair(x,0) with x a bottom-domain nonordinal.
Its distribution formula cannot be persistently false: a negative
certificate would force the impossible denial antecedent.

More strongly, after enlarging the source challenge a single completion
can satisfy every fresh distribution instance of this family whose
code is below an arbitrary internal prefix.  The construction sets the
common antecedent false; it does not assume joint completion existence.

This proves the repair step for the obstruction family, including its
nonstandard binder indices.  It does not establish all raw distribution
instances or Pieces.Origin.
-/
namespace LTF.RULES.DistRecovery
open LTF.A.Model LTF.H6
open Tower (names selector)
open Choice (chart negCode)
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M] {x q : M}

theorem nonnegative (dx : Names.domain x (num 0)) (nonord : Chains.NonOrd x) (i : M) :
    ¬ Free.Negative (names (num 0)) (chart selector)
      (DistCompletion.distribution i (Paths.denial 4)) (pair x (num 0)) := by
  intro no
  exact Paths.noPositive 4 dx nonord (Free.sides (Free.sides no).2).1

theorem completeLater (dx : Names.domain x (num 0)) (nonord : Chains.NonOrd x) (i : M) :
    ∃ bound, ∀ b, le bound b → ∀ p s,
      Free.Mask (names (num 0)) (chart selector) b p s →
      ∃ t, DistConstraints.Compatible p s q (pair x (num 0))
        (DistCompletion.distribution i (Paths.denial 4)) t :=
  DistConstraints.completeLater (nonnegative dx nonord i)

theorem preserve (dx : Names.domain x (num 0)) (nonord : Chains.NonOrd x) (i : M)
    (positive : Free.Positive (names (num 0)) (chart selector) q (pair x (num 0))) :
    ∀ b, ∃ p s, Free.Mask (names (num 0)) (chart selector) b p s ∧
      (∃ t, DistConstraints.Compatible p s q (pair x (num 0))
        (DistCompletion.distribution i (Paths.denial 4)) t) ∧
      ∀ t, DistConstraints.Compatible p s q (pair x (num 0))
        (DistCompletion.distribution i (Paths.denial 4)) t → bit t q :=
  DistConstraints.preserve (nonnegative dx nonord i) positive

/-- All fresh distribution codes that fit this internal prefix share
the same completion.  The old mask and assignment are unchanged. -/
def FamilyCompatible (p s k e a t : M) :=
  Free.Compatible p s (S (add k (negCode a))) e t ∧
  ∀ i, i ≠ num 0 → lt (DistCompletion.distribution i a) (S (add k (negCode a))) →
    bit t (DistCompletion.distribution i a)

theorem fromAbsent {p s k e a t : M}
    (compatible : Free.Compatible p s (S (add k (negCode a))) e t)
    (absent : ¬ bit t a) : FamilyCompatible p s k e a t := by
  refine ⟨compatible,?_⟩
  intro i _ low
  let left := atom 4 i (atom 3 a a)
  let right := atom 3 a (atom 4 i a)
  have bound : lt right (S (add k (negCode a))) :=
    lt_trans (Choice.rightSmall 3 left right) low
  exact (compatible.imp low).mpr fun _ =>
    (compatible.imp bound).mpr fun yes => (absent yes).elim

/-- The source bound forbids a positive assertion of the common
antecedent.  Its negation can then be realized along with every instance. -/
theorem jointLater (dx : Names.domain x (num 0)) (nonord : Chains.NonOrd x) (k : M) :
    ∃ bound, ∀ b, le bound b → ∀ p s,
      Free.Mask (names (num 0)) (chart selector) b p s →
      ∃ t, FamilyCompatible p s k (pair x (num 0)) (Paths.denial 4) t := by
  have possible : ¬ Free.Negative (names (num 0)) (chart selector)
      (negCode (Paths.denial 4)) (pair x (num 0)) :=
    fun no => Paths.noPositive 4 dx nonord (Free.positiveOfNeg no)
  obtain ⟨bound,complete⟩ := DistConstraints.completeLater (q := k) possible
  refine ⟨bound,?_⟩
  intro b larger p s mask
  obtain ⟨t,compatible,yes⟩ := complete b larger p s mask
  have low : lt (negCode (Paths.denial 4 : M))
      (S (add k (negCode (Paths.denial 4)))) :=
    lt_succ.mpr (le_add_left _ _)
  exact ⟨t,fromAbsent compatible ((compatible.neg low).mp yes)⟩

/-- Arbitrary internal old queries survive all these constraints
simultaneously, with an explicitly inhabited completion class. -/
theorem jointPreserve (dx : Names.domain x (num 0)) (nonord : Chains.NonOrd x)
    (positive : Free.Positive (names (num 0)) (chart selector) q (pair x (num 0))) :
    ∀ b, ∃ p s, Free.Mask (names (num 0)) (chart selector) b p s ∧
      (∃ t, FamilyCompatible p s q (pair x (num 0)) (Paths.denial 4) t) ∧
      ∀ t, FamilyCompatible p s q (pair x (num 0)) (Paths.denial 4) t → bit t q := by
  obtain ⟨bound,complete⟩ := jointLater dx nonord q
  intro b
  obtain ⟨p,s,mask,forced⟩ := positive (add b bound)
  refine ⟨p,s,Free.weakenBound mask (le_add_right _ _),
    complete _ (le_add_left _ _) p s mask,?_⟩
  intro t compatible
  have low : lt q (S (add q (negCode (Paths.denial 4 : M)))) :=
    lt_succ.mpr (le_add_right _ _)
  exact (forced t (compatible.1.atCode low)).mpr trivial

#print axioms nonnegative
#print axioms completeLater
#print axioms preserve
#print axioms fromAbsent
#print axioms jointLater
#print axioms jointPreserve
end LTF.RULES.DistRecovery
