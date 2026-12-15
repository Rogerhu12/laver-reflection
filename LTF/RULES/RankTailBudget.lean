import LTF.RULES.RankTailCollision
import LTF.RULES.SelectorTransport

/-! One budget covers every pair of universal source points in an
internal prefix. Least-update codes are bounded through their actual
functional graph. This permits the lower-rank query threshold to be
chosen before any root markers or masks in that prefix. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (selector)
variable {M : Type} [Ops M] [IsPA M]
variable {cut i a b e f x left right : M}

private def NextPoint (input output : M) :=
  ∃ e i x, input = pair e (pair i x) ∧ Next e i x output

private theorem nextPointDefined : Definable₂ (NextPoint (M := M)) := by
  unfold Definable₂ NextPoint Next Assignment.Change
  repeat' first
    | apply Assignment.dpLookup
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

private theorem nextPointUnique {input output other : M}
    (first : NextPoint input output) (second : NextPoint input other) :
    output = other := by
  obtain ⟨e,i,x,eq,left⟩ := first
  obtain ⟨f,j,y,same,right⟩ := second
  obtain ⟨rfl,indices⟩ := pair_inj (eq.symm.trans same)
  obtain ⟨rfl,rfl⟩ := pair_inj indices
  exact Choice.nextUnique left right

theorem nextBoxBound (sourceCut indexCut valueCut : M) :
    ∃ bound, ∀ e i x output, lt e sourceCut → lt i indexCut → lt x valueCut →
      Next e i x output → lt output bound := by
  obtain ⟨bound,bounded⟩ := CodeMap.partialBounded nextPointDefined
    (fun left right => nextPointUnique left right) (pair sourceCut (pair indexCut valueCut))
  refine ⟨bound,?_⟩
  intro e i x output se si sx next
  exact bounded (pair e (pair i x)) output
    (pair_lt_pair se (pair_lt_pair si sx)) ⟨e,i,x,rfl,next⟩

def prefixWitnessLimit (cut : M) := witnessLimit cut cut

theorem sourcePointParts (small : lt (pair (atom 4 i a) e) cut) :
    lt i cut ∧ lt a cut ∧ lt e cut := by
  have source : lt (atom 4 i a) cut :=
    lt_trans (fst_lt_pair (atom 4 i a) e) small
  exact ⟨lt_trans (Choice.leftSmall 4 i a) source,
    lt_trans (Choice.rightSmall 4 i a) source,
    lt_trans (snd_lt_pair (atom 4 i a) e) small⟩

theorem witnessLimitBelow (source : le f cut) (body : le b cut) :
    le (witnessLimit f b) (prefixWitnessLimit cut) := by
  have sum : le (add f b) (add cut cut) :=
    le_trans (add_le_add_right source b) (add_le_add_left body cut)
  exact SelectorTransport.limMono
    (SelectorTransport.successorMono (SelectorTransport.successorMono sum))

/-- Both body-source pairs lie in the same bounded query prefix for
all roots in the given source prefix and all actual negative witnesses. -/
theorem queryBox (cut : M) :
    ∃ bound, ∀ i a b e f,
      lt (pair (atom 4 i a) e) cut → lt (pair (atom 4 i b) f) cut →
      ∀ x, chart selector i b f x → ∀ left right,
        Next e i x left → Next f i x right →
          lt x (prefixWitnessLimit cut) ∧
          lt (pair a left) bound ∧ lt (pair b right) bound := by
  obtain ⟨updates,bounded⟩ := nextBoxBound cut cut (prefixWitnessLimit cut)
  refine ⟨pair cut updates,?_⟩
  intro i a b e f first second x selected left right nextLeft nextRight
  have p := sourcePointParts first
  have q := sourcePointParts second
  have witness : lt x (prefixWitnessLimit cut) :=
    lt_of_lt_of_le (selectorSmall selected) (witnessLimitBelow (.inl q.2.2) (.inl q.2.1))
  exact ⟨witness,
    pair_lt_pair p.2.1 (bounded e i x left p.2.2 p.1 witness nextLeft),
    pair_lt_pair q.2.1 (bounded f i x right q.2.2 q.1 witness nextRight)⟩

/-- This bound is uniform in the eventual masks, all source points,
the common source degree, and the chosen negative response. -/
theorem reductionBox (cut : M) :
    ∃ bound, ∀ h r i a b e f p s u v challenge otherChallenge key,
      lt (pair (atom 4 i a) e) cut → lt (pair (atom 4 i b) f) cut →
      le (prefixWitnessLimit cut) challenge →
      Mask h challenge p s → Mask h otherChallenge u v →
      Assignment.Admissible (Tower.names h) e →
      Assignment.Admissible (Tower.names h) f →
      mark p (atom 4 i a) e → mark v (atom 4 i b) f →
      Key.Graph (num 0) e (atom 4 i a) key →
      Key.Graph (num 0) f (atom 4 i b) key →
      KeyDegree.Degree (atom 4 i a) r →
        Nonempty (Queries h r bound p s u v a b e f i) := by
  obtain ⟨bound,bounded⟩ := queryBox cut
  refine ⟨bound,?_⟩
  intro h r i a b e f p s u v challenge otherChallenge key
    first second large leftMask rightMask ae af positive negative leftKey rightKey degree
  have rightParts := sourcePointParts second
  exact reduce
    (fun x selected left right nextLeft nextRight =>
      (bounded i a b e f first second x selected left right nextLeft nextRight).2)
    (le_trans (witnessLimitBelow (.inl rightParts.2.2) (.inl rightParts.2.1)) large)
    leftMask rightMask ae af positive negative leftKey rightKey degree

#print axioms nextBoxBound
#print axioms queryBox
#print axioms reductionBox
end LTF.RULES.RankTail
