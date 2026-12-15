import LTF.RULES.RankTailResponseSeed
import LTF.RULES.RankTailPrefixChoice

/-! The exact remaining positive-source step feeds the unchanged Joint
predicate. Every other sign, local checked field and coherence condition
is consumed explicitly; this file does not assume patch closure. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r top p s a b cut t u : M}

theorem GlobalFiniteTable.matchPrefix
    (table : GlobalFiniteTable h p s cut t)
    (matching : ExtendibleTables.Prefix cut t u) :
    GlobalFiniteTable h p s cut u := by
  refine ⟨?_,?_⟩
  · intro c e admitted small
    obtain ⟨row,checked,reads⟩ := table.1 c e admitted small
    refine ⟨row,checked,?_⟩
    intro d lower
    exact (reads d lower).trans
      (matching (pair d e) (MultiArchiveMax.pointSmall (lt_succ.mp lower) small))
  · intro c e d f key first second wc wd ec ef left right
    exact (matching (pair c e) first).symm.trans
      ((table.2 c e d f key first second wc wd ec ef left right).trans
        (matching (pair d f) second))

/-- Changing support labels requires their actual signs at every
query inspected by a local projection. All raw rules stay literal. -/
theorem GlobalFiniteTable.withSigns
    (table : GlobalFiniteTable h p s cut t)
    (signs : ∀ c e, Assignment.Admissible (names h) e → lt (pair c e) cut →
      (mark a c e → mark t c e) ∧ (mark b c e → ¬ mark t c e)) :
    GlobalFiniteTable h a b cut t := by
  refine ⟨?_,table.2⟩
  intro c e admitted small
  obtain ⟨row,checked,matching⟩ := table.1 c e admitted small
  refine ⟨row,⟨⟨checked.1.1,?_⟩,checked.2⟩,matching⟩
  intro d lower
  have point := MultiArchiveMax.pointSmall (lt_succ.mp lower) small
  exact ⟨fun yes => (matching d lower).mpr ((signs d e admitted point).1 yes),
    fun no yes => (signs d e admitted point).2 no ((matching d lower).mp yes)⟩

namespace ResponsePrefixes

def TopPositive (h r p cut t : M) :=
  ∀ i body e, mark p (atom 4 i body) e → Degree (atom 4 i body) r →
    Assignment.Admissible (names h) e → lt (pair (atom 4 i body) e) cut →
      mark t (atom 4 i body) e

/-- An actual continuation already carries all six checked fields.
The proved seed-negative and missed-positive consumers provide exactly
the sign replacement required to restore the full seed. -/
theorem restoreSeed
    (stable : ExtendibleTables.Extendible (Family h r p s) cut t)
    (seed : Live h p s) (largest : SeedRanks.Maximum p s r)
    (large : le (num 16) r) (positive : TopPositive h r p cut t) :
    GlobalFiniteTable h p s cut t := by
  obtain ⟨fresh,good,matching⟩ := stable cut (le_refl cut)
  obtain ⟨actualP,actualS,leftP,leftS,_,_,_,_,table⟩ := good
  have current : GlobalFiniteTable h leftP leftS cut t :=
    table.matchPrefix matching.symm
  apply current.withSigns
  intro c e admitted small
  constructor
  · intro marked
    apply Classical.byContradiction
    intro missing
    obtain ⟨i,body,shape,rank⟩ :=
      missedPositive stable seed largest large marked admitted small missing
    subst c
    exact missing (positive i body e marked rank admitted small)
  · exact fun marked => seedNegative stable seed largest large marked admitted small

/-- This is the precise, still-open input about the actual preferred
response prefix. The attained source degree and key bound are fixed
before selecting that prefix. -/
def HighestInput (h top : M) :=
  ∀ p s r cut columns t,
    Live h p s → SeedRanks.Maximum p s r → lt r top → le (num 16) r →
    (∀ c e key, lt (pair c e) cut → Key.Graph (num 0) e c key → lt key columns) →
    Best h r p s cut columns top t → TopPositive h r p cut t

/-- The full Joint step is reduced to highest positive source rows;
empty seeds, atomic seeds, all lower rows and negative rows are proved
branches, not additional inputs. -/
theorem jointStep
    (lowerJoint : ∀ r, lt r top → Joint h r)
    (highest : HighestInput h top) : Joint h top := by
  intro p s source cut
  rcases SeedRanks.split source.live source.closed with empty | atomic |
    ⟨r,largest,smaller,large⟩
  · exact empty.2 cut
  · exact atomic.2.2 cut
  · obtain ⟨columns,keys⟩ := Key.pointBound cut
    obtain ⟨t,best⟩ := choose source.live (lowerJoint r smaller) large cut columns top
    exact ⟨t,restoreSeed best.stable source.live largest large
      (highest p s r cut columns t source.live largest smaller large keys best)⟩

#print axioms restoreSeed
#print axioms jointStep
end ResponsePrefixes
#print axioms GlobalFiniteTable.matchPrefix
#print axioms GlobalFiniteTable.withSigns
end LTF.RULES.RankTail
