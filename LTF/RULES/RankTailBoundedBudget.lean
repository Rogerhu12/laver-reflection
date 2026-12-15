import LTF.RULES.RankTailBoundedResponse
import LTF.RULES.RankTailFiniteCatalogue
import LTF.RULES.RankTailRefutationQueries
import LTF.RULES.RankTailFiniteResponses

/-! Budgets extracted from actual raw catalogues. Source points,
lookup values, negative selector witnesses, and every least update
in the finite value range are bounded before a mask is chosen. -/
namespace LTF.RULES.RankTail.BoundedResponses
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names selector)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {sourceCut rows nodes points queryCut cut k i body env value updated : M}

def UpdateBox (nodes values points : M) :=
  ∀ i body env value updated,
    lt (pair (atom 4 i body) env) nodes → lt value values →
    Next env i value updated → lt (pair body updated) points

def Budget (sourceCut rows nodes points : M) :=
  le sourceCut nodes ∧ le nodes points ∧
    (∀ head tail env, FiniteCut.At rows head tail env →
      lt (pair head env) nodes ∧ lt (pair tail env) nodes) ∧
    UpdateBox nodes (prefixWitnessLimit nodes) points

theorem Budget.sourcePoint (budget : Budget sourceCut rows nodes points)
    {head : M} (small : lt (pair head env) sourceCut) :
    lt (pair head env) nodes := lt_of_lt_of_le small budget.1

theorem Budget.headPoint (budget : Budget sourceCut rows nodes points)
    {head tail : M} (row : FiniteCut.At rows head tail env) :
    lt (pair head env) nodes := (budget.2.2.1 head tail env row).1

theorem Budget.tailPoint (budget : Budget sourceCut rows nodes points)
    {head tail : M} (row : FiniteCut.At rows head tail env) :
    lt (pair tail env) points :=
  lt_of_lt_of_le (budget.2.2.1 head tail env row).2 budget.2.1

theorem Budget.allUpdates (budget : Budget sourceCut rows nodes points) :
    UpdateBox nodes (prefixWitnessLimit nodes) points := budget.2.2.2

theorem selectorBelow (small : lt (pair (atom 4 i body) env) nodes)
    (selected : Choice.chart selector i body env value) :
    lt value (prefixWitnessLimit nodes) := by
  have parts := sourcePointParts small
  exact lt_of_lt_of_le (selectorSmall selected)
    (witnessLimitBelow (le_of_lt parts.2.2) (le_of_lt parts.2.1))

theorem Budget.box (budget : Budget sourceCut rows nodes points) :
    Windows.Box nodes points := by
  intro i a b e f first second x selected left right nextLeft nextRight
  have below := selectorBelow second selected
  exact ⟨below,budget.allUpdates i a e x left first below nextLeft,
    budget.allUpdates i b f x right second below nextRight⟩

/-- Lookup values and all actual selector witnesses use this same
fixed value interval, and the resulting body queries use one box. -/
theorem Budget.lookup {a b e f name left right : M}
    (budget : Budget sourceCut rows nodes points)
    (first : lt (pair (atom 4 i a) e) nodes)
    (second : lt (pair (atom 4 i b) f) nodes)
    (read : Lookup f name value)
    (nextLeft : Next e i value left) (nextRight : Next f i value right) :
    lt value (prefixWitnessLimit nodes) ∧
      lt (pair a left) points ∧ lt (pair b right) points :=
  budget.box i a b e f first second value
    (Tower.available i b f name value read) left right nextLeft nextRight

/-- A real full-formula query prefix yields the complete finite
response budget. The least-update graph is bounded for every value
in the range, not merely for values already chosen by a selector. -/
theorem fromQueries
    (queries : FiniteRefutation.Queries rows cut k queryCut)
    (sourceCut : M) :
    ∃ nodes points, Budget sourceCut rows nodes points := by
  let nodes := S (add sourceCut queryCut)
  obtain ⟨updates,bounded⟩ := nextBoxBound nodes nodes (prefixWitnessLimit nodes)
  let points := add nodes (pair nodes updates)
  have sourceRoom : le sourceCut nodes :=
    le_trans (le_add_right sourceCut queryCut) (le_of_lt (lt_succ_self _))
  have queryRoom : le queryCut nodes :=
    le_trans (le_add_left sourceCut queryCut) (le_of_lt (lt_succ_self _))
  refine ⟨nodes,points,sourceRoom,le_add_right nodes (pair nodes updates),?_,?_⟩
  · intro head tail env row
    have whole := queries.2.2 head tail env row
    exact ⟨lt_of_lt_of_le
      (MultiArchiveMax.pointSmall (le_of_lt (Choice.leftSmall 3 head tail)) whole) queryRoom,
      lt_of_lt_of_le
      (MultiArchiveMax.pointSmall (le_of_lt (Choice.rightSmall 3 head tail)) whole) queryRoom⟩
  · intro i body env value updated small allowed next
    have parts := sourcePointParts small
    exact lt_of_lt_of_le
      (pair_lt_pair parts.2.1
        (bounded env i value updated parts.2.2 parts.1 allowed next))
      (le_add_left nodes (pair nodes updates))

/-- Both the internal raw catalogue and its complete query/budget
data are constructed before selecting any mask or table. -/
theorem catalogueBudget (cut sourceCut initial : M) :
    ∃ rows queryCut nodes points, FiniteCut.Catalogue cut rows ∧
      FiniteRefutation.Queries rows cut initial queryCut ∧
      Budget sourceCut rows nodes points := by
  obtain ⟨rows,catalogue⟩ := FiniteCut.catalogue cut
  obtain ⟨queryCut,queries⟩ := FiniteRefutation.queries rows cut initial
  obtain ⟨nodes,points,budget⟩ := fromQueries queries sourceCut
  exact ⟨rows,queryCut,nodes,points,catalogue,queries,budget⟩

theorem Budget.distributionTarget {j a b : M}
    (budget : Budget sourceCut rows nodes points)
    (row : FiniteCut.At rows (atom 4 j (atom 3 a b))
      (atom 3 a (atom 4 j b)) env) :
    lt (pair (atom 4 j b) env) nodes := by
  have tail := (budget.2.2.1 _ _ _ row).2
  exact MultiArchiveMax.pointSmall
    (le_of_lt (Choice.rightSmall 3 a (atom 4 j b))) tail

/-- One table supplies all bounded values of every relevant actual
positive parent, after one challenge chosen from the fixed budget. -/
theorem prepare {h top : M}
    (lowerJoint : ∀ degree, lt degree top → Joint h degree)
    (queries : FiniteRefutation.Queries rows cut k queryCut)
    (sourceCut requested : M) :
    ∃ nodes points challenge, Budget sourceCut rows nodes points ∧
      le requested challenge ∧ le (prefixWitnessLimit nodes) challenge ∧
      ∀ degree, lt degree top → ∀ p s u v,
        Mask h challenge p s →
        RankSlice.Slice p degree u → RankSlice.Slice s degree v →
        ∃ table, GlobalFiniteTable h u v points table ∧
          ∀ i body env, mark p (atom 4 i body) env →
            Degree (atom 4 i body) degree →
            Assignment.Admissible (names h) env →
            lt (pair (atom 4 i body) env) sourceCut →
            ∀ value updated, lt value (prefixWitnessLimit nodes) →
              names h value → Next env i value updated →
              mark table body updated := by
  obtain ⟨nodes,points,budget⟩ := fromQueries queries sourceCut
  obtain ⟨challenge,enough,all⟩ := Windows.uniformBound lowerJoint points
    (add requested (prefixWitnessLimit nodes))
  have requestedRoom : le requested challenge :=
    le_trans (le_add_right requested (prefixWitnessLimit nodes)) enough
  have valueRoom : le (prefixWitnessLimit nodes) challenge :=
    le_trans (le_add_left requested (prefixWitnessLimit nodes)) enough
  refine ⟨nodes,points,challenge,budget,requestedRoom,valueRoom,?_⟩
  intro degree below p s u v source left right
  obtain ⟨table,joint⟩ := all degree below u v
    (source.clip left right) (RankPersistent.closed left right)
  refine ⟨table,joint,?_⟩
  intro i body env marked rank typed small value updated allowed domain next
  have query := budget.allUpdates i body env value updated
    (budget.sourcePoint small) allowed next
  exact FiniteResponses.parentResponse source marked rank typed domain
    (.inl (lt_of_lt_of_le allowed valueRoom)) next left right joint query

#print axioms Budget.box
#print axioms fromQueries
#print axioms catalogueBudget
#print axioms prepare
end LTF.RULES.RankTail.BoundedResponses
