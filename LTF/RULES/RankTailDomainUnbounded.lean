import LTF.RULES.RankTailCollision

/-! The actual Tower domain is unbounded at every internal height.
The height bounds ordinal block indices, not the coordinates inside
the zeroth ordinal block. A literal finite-domain satisfaction table
cannot enumerate this domain, even for a fixed one-slot assignment
shape. This does not rule out finite query tables or prove a failure
of Joint. -/
namespace LTF.RULES.RankTail.DomainUnbounded
open LTF.A.Model LTF.H6
open Diagonal (Lookup)
open Tower (names selector)
open Choice (Next chart)
variable {M : Type} [Ops M] [IsPA M]
variable {h x : M}

/-- These witnesses are already admitted by the original domain
definition, including at height zero. -/
theorem betaAbove (h bound : M) :
    names h (pair (num 0) bound) ∧ lt bound (pair (num 0) bound) :=
  ⟨Assignment.betaDomain h bound,snd_lt_pair (num 0) bound⟩

theorem unbounded (h bound : M) : ∃ x, names h x ∧ lt bound x :=
  ⟨pair (num 0) bound,betaAbove h bound⟩

theorem noUpper (h : M) : ¬ ∃ bound, ∀ x, names h x → le x bound := by
  rintro ⟨bound,upper⟩
  obtain ⟨x,domain,large⟩ := unbounded h bound
  exact not_lt_of_le (upper x domain) large

/-- Even a finite code containing all domain labels is impossible;
the stronger demand for an exact enumeration is therefore impossible. -/
theorem noFiniteCover (h code : M) :
    ¬ ∀ x, names h x → bit code x := by
  intro cover
  obtain ⟨x,domain,large⟩ := unbounded h code
  exact lt_irrefl _ (lt_trans (Names.bit_lt (cover x domain)) large)

theorem singleAdmitted (domain : names h x) :
    Assignment.Admissible (names h) (pair x (num 0)) := by
  intro i y read
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · have equal : y = x := Diagonal.unique read (Assignment.first x (num 0))
    rw [equal]
    exact domain
  · have equal : y = num 1 :=
      Diagonal.unique ((Assignment.tail x (num 0) i y).mp read) (Assignment.nilValue i)
    rw [equal]
    exact Assignment.defaultDomain h

/-- The syntax support of these assignments has just one slot.
Every later slot has the original default value. Their values and
codes still have no uniform bound. -/
theorem canonicalAbove (h bound : M) :
    ∃ x, names h x ∧
      Assignment.Admissible (names h) (pair x (num 0)) ∧
      Lookup (pair x (num 0)) (num 0) x ∧
      (∀ i, Lookup (pair x (num 0)) (S i) (num 1)) ∧
      lt bound (pair x (num 0)) := by
  obtain ⟨x,domain,large⟩ := unbounded h bound
  exact ⟨x,domain,singleAdmitted domain,Assignment.first x (num 0),
    fun i => (Assignment.tail x (num 0) i (num 1)).mpr (Assignment.nilValue i),
    lt_trans large (fst_lt_pair x (num 0))⟩

/-- A fixed formula code does not make its complete assignment
space a finite source-pair table. The query point displayed here is
an actual admitted canonical assignment, not an arbitrary raw code. -/
theorem missingCanonicalPoint (h formula table : M) :
    ∃ x, names h x ∧
      Assignment.Admissible (names h) (pair x (num 0)) ∧
      ¬ mark table formula (pair x (num 0)) := by
  obtain ⟨x,domain,admitted,_,_,large⟩ := canonicalAbove h table
  refine ⟨x,domain,admitted,?_⟩
  intro hit
  have pointLarge : lt table (pair formula (pair x (num 0))) :=
    lt_trans large (snd_lt_pair formula (pair x (num 0)))
  exact lt_irrefl _ (lt_trans (Names.bit_lt hit) pointLarge)

/-- A single fixed challenge still tests only a bounded set of
values, including its actual selector. It cannot cover all names. -/
theorem beyondChallenge (h challenge i body env : M) :
    ∃ x, names h x ∧
      ¬ (lt x challenge ∨ chart selector i body env x) := by
  obtain ⟨x,domain,large⟩ := unbounded h (add challenge (witnessLimit env body))
  have pastChallenge : lt challenge x :=
    lt_of_le_of_lt (le_add_right challenge (witnessLimit env body)) large
  have pastSelector : lt (witnessLimit env body) x :=
    lt_of_le_of_lt (le_add_left challenge (witnessLimit env body)) large
  refine ⟨x,domain,?_⟩
  rintro (small | selected)
  · exact lt_irrefl _ (lt_trans small pastChallenge)
  · exact lt_irrefl _ (lt_trans (selectorSmall selected) pastSelector)

/-- Across all challenges the actual positive binder responses
range beyond every bound, with genuine least updates and admissible
updated assignments. No truth predicate is assumed. -/
theorem laterChallenge (h i body env bound : M)
    (admitted : Assignment.Admissible (names h) env) :
    ∃ challenge x updated,
      names h x ∧ lt bound x ∧
      (lt x challenge ∨ chart selector i body env x) ∧
      Next env i x updated ∧ Assignment.Admissible (names h) updated := by
  obtain ⟨x,domain,large⟩ := unbounded h bound
  obtain ⟨updated,nextValue⟩ := Choice.nextExists env i x
  exact ⟨S x,x,updated,domain,large,.inl (lt_succ_self x),
    nextValue,Assignment.preserves admitted domain nextValue.1⟩

#print axioms unbounded
#print axioms noUpper
#print axioms noFiniteCover
#print axioms canonicalAbove
#print axioms missingCanonicalPoint
#print axioms beyondChallenge
#print axioms laterChallenge
end LTF.RULES.RankTail.DomainUnbounded
