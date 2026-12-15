import LTF.RULES.RankTailWindowClosure

/-! The seed summand in the actual Cover already protects every
fixed original source below all proper rank windows, independently
of start. This excludes the degree-blind construction for those
literal source points and their same-environment smaller spellings.
It does not identify arbitrary alias updates with a graded truth
profile or supply a matching completion. -/
namespace LTF.RULES.RankTail.WindowClosure
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next chart)
open Tower (selector)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {seed n start plan q upper lower sourceCode c d e : M}

theorem witnessAbove (cut : M) : lt cut (prefixWitnessLimit cut) := by
  change lt cut (Tower.lim (S (S (add cut cut))))
  have before : lt cut (S (S (add cut cut))) :=
    lt_of_le_of_lt (le_add_right cut cut)
      (lt_trans (lt_succ_self (add cut cut)) (lt_succ_self (S (add cut cut))))
  exact lt_trans before (Tower.lt_lim _)

theorem coverRoom (covered : Windows.Cover seed upper lower) :
    lt seed lower ∧ lt upper lower := by
  have expanded : lt (S (add seed upper)) lower :=
    lt_of_lt_of_le (witnessAbove (S (add seed upper))) covered.1
  exact ⟨lt_trans
    (lt_of_le_of_lt (le_add_right seed upper) (lt_succ_self _)) expanded,
    lt_trans (lt_of_le_of_lt (le_add_left seed upper) (lt_succ_self _)) expanded⟩

/-- A proper rank window contains the fixed seed bound even when
the top start value is zero. This follows from the original Cover. -/
theorem seedRoom
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (inside : lt q n) (atRank : Lookup plan q upper) : lt seed upper :=
  (coverRoom (built.coverBelow inside (le_refl n) built.1 atRank)).1

theorem fixedSourcePoint
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (inside : lt q n) (atRank : Lookup plan q upper)
    (marked : mark sourceCode c e) (sourceRoom : le sourceCode seed)
    (smaller : le d c) : lt (pair d e) upper := by
  have original : lt (pair c e) seed :=
    lt_of_lt_of_le (Names.bit_lt marked) sourceRoom
  exact lt_trans (MultiArchiveMax.pointSmall smaller original)
    (seedRoom built inside atRank)

/-- In particular every projected right-child head at its original
assignment avoids the blind-window criterion. The original mark
provides the source-code bound; no start inequality is added. -/
theorem fixedSourceNoBlind
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (inside : lt q n) (atRank : Lookup plan q upper)
    (marked : mark sourceCode c e) (sourceRoom : le sourceCode seed)
    (smaller : le d c) (formed : WF d) (degree : Degree d q) :
    lt q upper := by
  have point := fixedSourcePoint built inside atRank marked sourceRoom smaller
  exact lt_of_le_of_lt (KeyDegree.nonincrease formed degree)
    (lt_trans (fst_lt_pair d e) point)

/-- The literal positive/negative seed sum is one existing choice
of the Cover parameter. Future extension-mask codes are not used. -/
theorem signedSeedPoint {seedP seedS : M}
    (built : Windows.Plan (Windows.Cover (add seedP seedS)) n start plan)
    (inside : lt q n) (atRank : Lookup plan q upper)
    (marked : mark seedP c e ∨ mark seedS c e) (smaller : le d c) :
    lt (pair d e) upper := by
  rcases marked with positive | negative
  · exact fixedSourcePoint built inside atRank positive
      (le_add_right seedP seedS) smaller
  · exact fixedSourcePoint built inside atRank negative
      (le_add_left seedP seedS) smaller

/-- Cover simultaneously bounds the unchanged original source and
a later raw alias query. The conclusion is geometric only: it does
not claim that the old source body has the alias's smaller degree. -/
theorem seedAliasUpdate {i a b f value left right : M}
    (covered : Windows.Cover seed upper lower)
    (source : lt (pair (atom 4 i a) e) seed)
    (aliasPoint : lt (pair (atom 4 i b) f) upper)
    (selected : chart selector i b f value)
    (sourceNext : Next e i value left) (aliasNext : Next f i value right) :
    lt value (prefixWitnessLimit (S (add seed upper))) ∧
      lt (pair a left) lower ∧ lt (pair b right) lower := by
  have first : lt (pair (atom 4 i a) e) (S (add seed upper)) :=
    lt_of_lt_of_le source
      (le_trans (le_add_right seed upper) (le_of_lt (lt_succ_self _)))
  have second : lt (pair (atom 4 i b) f) (S (add seed upper)) :=
    lt_of_lt_of_le aliasPoint
      (le_trans (le_add_left seed upper) (le_of_lt (lt_succ_self _)))
  exact covered.2 i a b e f first second value selected left right sourceNext aliasNext

#print axioms coverRoom
#print axioms seedRoom
#print axioms fixedSourceNoBlind
#print axioms signedSeedPoint
#print axioms seedAliasUpdate
end LTF.RULES.RankTail.WindowClosure
