import LTF.H6.Coherence

/-! The exact source-bound criterion for one extra Boolean constraint.
Every code and assignment is internal to the arbitrary PA model. -/
namespace LTF.RULES.DistConstraints
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {D : M → Prop} {W : Choice.Choices M} {c e q : M}

/-- Keep both the query code and the extra constraint in the prefix. -/
def Compatible (p s q e c t : M) :=
  Free.Compatible p s (S (add q c)) e t ∧ bit t c

/-- Failure of persistent falsity gives a source challenge after which
every original mask has a completion satisfying the extra constraint. -/
theorem completeLater (possible : ¬ Free.Negative D W c e) :
    ∃ bound, ∀ b, le bound b → ∀ p s, Free.Mask D W b p s →
      ∃ t, Compatible p s q e c t := by
  obtain ⟨bound,blocked⟩ := Classical.not_forall.mp possible
  refine ⟨bound,?_⟩
  intro b larger p s mask
  have source := Free.weakenBound mask larger
  have witness : ∃ t, Free.Compatible p s (S c) e t ∧ bit t c := by
    apply Classical.byContradiction
    intro none
    apply blocked
    refine ⟨p,s,source,?_⟩
    intro t compatible
    exact iff_of_false (fun yes => none ⟨t,compatible,yes⟩) id
  obtain ⟨t,old,yes⟩ := witness
  obtain ⟨u,new,keep⟩ := Free.extend mask old (S (add q c))
  exact ⟨u,new,(keep _ (lt_succ_self _)).mp yes⟩

theorem criterion :
    (∃ bound, ∀ b, le bound b → ∀ p s, Free.Mask D W b p s →
      ∃ t, Compatible p s q e c t) ↔ ¬ Free.Negative D W c e := by
  constructor
  · rintro ⟨bound,complete⟩ negative
    obtain ⟨p,s,mask,forced⟩ := negative bound
    obtain ⟨t,compatible,yes⟩ := complete bound (le_refl _) p s mask
    have low : lt c (S (add q c)) := lt_succ.mpr (le_add_left _ _)
    exact (forced t (compatible.atCode low)).mp yes
  · exact completeLater

/-- Take the old certificate at b+bound and then lower its challenge.
Completion existence and preservation of the query are both supplied. -/
theorem preserve (possible : ¬ Free.Negative D W c e)
    (positive : Free.Positive D W q e) :
    ∀ b, ∃ p s, Free.Mask D W b p s ∧
      (∃ t, Compatible p s q e c t) ∧
      ∀ t, Compatible p s q e c t → bit t q := by
  obtain ⟨bound,complete⟩ := completeLater (q := q) possible
  intro b
  obtain ⟨p,s,mask,forced⟩ := positive (add b bound)
  refine ⟨p,s,Free.weakenBound mask (le_add_right _ _),
    complete _ (le_add_left _ _) p s mask,?_⟩
  intro t compatible
  have low : lt q (S (add q c)) := lt_succ.mpr (le_add_right _ _)
  exact (forced t (compatible.1.atCode low)).mpr trivial

#print axioms completeLater
#print axioms criterion
#print axioms preserve
end LTF.RULES.DistConstraints
