import LTF.RULES.RankTailQuantifierFreeNegative
import LTF.H6.FreeGen

/-! Return the actual QF values to the unchanged original Free
interpretation. The finite atomic diagram forces its value in
ordinary Boolean completions, without using CheckedTables or Joint.
Positive universals then agree with all actual domain updates at
every height. The negative converse at height zero uses a genuine
permitted counter, not an assumed totality of the interpretation. -/
namespace LTF.RULES.RankTail.QuantifierFree.Original
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
open AtomicPrefix (Value)
variable {M : Type} [Ops M] [IsPA M]
variable {h c e p s i body : M}

/-- Only the original Boolean laws and actual atomic marks are
used. The table has no checked logical-rule fields. -/
theorem atomicForce (member : Form c)
    (covers : AtomicPrefix.Covers (S (pair c e)) p s) :
    Free.Forces p s c e (Value c e) := by
  intro row table
  apply localRead table.1 _ member (lt_succ_self c)
  intro d shape small
  have point : lt (pair d e) (S (pair c e)) :=
    MultiArchiveMax.pointSmall (lt_succ.mp small) (lt_succ_self (pair c e))
  have asserted := covers d e point shape
  have actual := table.2 d small
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    exact actual.2 (asserted.2 no) yes
  · exact fun yes => actual.1 (asserted.1 yes)

/-- The same finite atomic support works at every original
challenge. No source from the revised interpretation is substituted. -/
theorem positive (member : Form c) (yes : Value c e) :
    Free.Positive (names h) (chart selector) c e := by
  obtain ⟨p,s,signs⟩ := AtomicPrefix.collect (S (pair c e))
  have forced := atomicForce member signs.covers
  intro challenge
  refine ⟨p,s,atomicOriginal (signs.mask h challenge) signs.atomic challenge,?_⟩
  intro row table
  exact (forced row table).trans (iff_of_true yes trivial)

theorem negative (member : Form c) (no : ¬ Value c e) :
    Free.Negative (names h) (chart selector) c e := by
  obtain ⟨p,s,signs⟩ := AtomicPrefix.collect (S (pair c e))
  have forced := atomicForce member signs.covers
  intro challenge
  refine ⟨p,s,atomicOriginal (signs.mask h challenge) signs.atomic challenge,?_⟩
  intro row table
  exact (forced row table).trans (iff_of_false no id)

theorem positive_iff (member : Form c) :
    Free.Positive (names h) (chart selector) c e ↔ Value c e := by
  constructor
  · intro source
    exact Classical.byContradiction
      (fun denied => Free.exclude source (negative member denied))
  · exact positive member

theorem negative_iff (member : Form c) :
    Free.Negative (names h) (chart selector) c e ↔ ¬ Value c e := by
  constructor
  · intro source yes
    exact Free.exclude (positive member yes) source
  · exact negative member

/-- This direction needs no bound or selector replacement: original
positive instantiation answers every actual domain value. -/
theorem universalPositive_iff (member : Form body) :
    Free.Positive (names h) (chart selector) (atom 4 i body) e ↔
      AllValues h i body e := by
  constructor
  · intro source value updated domain next
    exact (positive_iff member).mp (Free.positiveInstance source domain next)
  · intro values
    exact Free.genAt i (fun value domain updated next =>
      positive member (values value updated domain next))

/-- The full negative converse is proved at the height where the
small atomic-diagram replacement is available. The original
selector and the same original interpretation are retained. -/
theorem universalNegativeAtZero_iff (member : Form body)
    (admitted : Assignment.Admissible (names (num 0)) e) :
    Free.Negative (names (num 0)) (chart selector) (atom 4 i body) e ↔
      ¬ AllValues (num 0) i body e := by
  constructor
  · intro source values
    exact Free.exclude ((universalPositive_iff member).mpr values) source
  · intro denied
    obtain ⟨value,updated,domain,allowed,next,no⟩ :=
      counterFromNotAllValues member admitted denied
    exact Free.negativeAll domain allowed next (negative member no)

#print axioms atomicForce
#print axioms positive_iff
#print axioms negative_iff
#print axioms universalPositive_iff
#print axioms universalNegativeAtZero_iff
end LTF.RULES.RankTail.QuantifierFree.Original
