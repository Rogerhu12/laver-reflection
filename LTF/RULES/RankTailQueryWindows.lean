import LTF.RULES.RankTailWindows

/-! Concrete windows for the actual selector and least updates.
Each expansion covers all fixed-seed source points together with
the current raw-rule prefix. The entire internal sequence exists
before any mask or witness is selected. -/
namespace LTF.RULES.RankTail.Windows
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (chart Next)
open Tower (selector)
variable {M : Type} [Ops M] [IsPA M]
variable {p source bound larger upper lower n start plan q t : M}

def Box (source bound : M) :=
  ∀ i a b e f,
    lt (pair (atom 4 i a) e) source →
    lt (pair (atom 4 i b) f) source →
    ∀ x, chart selector i b f x → ∀ left right,
      Next e i x left → Next f i x right →
        lt x (prefixWitnessLimit source) ∧
        lt (pair a left) bound ∧ lt (pair b right) bound

def Cover (p upper lower : M) :=
  le (prefixWitnessLimit (S (add p upper))) lower ∧
    Box (S (add p upper)) lower

theorem Box.grow (covered : Box source bound) (more : le bound larger) :
    Box source larger := by
  intro i a b e f first second x selected left right nextLeft nextRight
  obtain ⟨value,one,two⟩ :=
    covered i a b e f first second x selected left right nextLeft nextRight
  exact ⟨value,lt_of_lt_of_le one more,lt_of_lt_of_le two more⟩

theorem Cover.grow (covered : Cover p upper lower) (more : le lower larger) :
    Cover p upper larger :=
  ⟨le_trans covered.1 more,covered.2.grow more⟩

theorem coverDefined (p : M) : Definable₂ (Cover p) := by
  unfold Definable₂ Cover Box prefixWitnessLimit witnessLimit Tower.lim Tower.cap
    atom le S
  repeat' first
    | apply nextDef
    | apply selectorDef
    | apply dt_pair
    | apply dt_pow
    | apply dt_mul
    | apply dt_add
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_eq
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all

theorem coverExists (p upper : M) : ∃ lower, le upper lower ∧ Cover p upper lower := by
  obtain ⟨raw,queries⟩ := queryBox (S (add p upper))
  let witness := prefixWitnessLimit (S (add p upper))
  let lower := add upper (add witness raw)
  have fromRaw : le raw lower :=
    le_trans (le_add_left witness raw) (le_add_left upper (add witness raw))
  have fromWitness : le witness lower :=
    le_trans (le_add_right witness raw) (le_add_left upper (add witness raw))
  exact ⟨lower,le_add_right upper (add witness raw),fromWitness,
    Box.grow queries fromRaw⟩

/-- This uses the internal Plan construction with the concrete
fixed-seed selector and update bounds. -/
theorem build (p n start : M) : ∃ plan, Plan (Cover p) n start plan :=
  existsPlan (coverDefined p) (coverExists p) n start

/-- A query at degree q fits every strictly lower-degree window,
not only the immediately adjacent window. -/
theorem Plan.coverBelow (built : Plan (Cover p) n start plan)
    (smaller : lt t q) (within : le q n)
    (atUpper : Lookup plan q upper) (atLower : Lookup plan t lower) :
    Cover p upper lower := by
  rcases zero_or_succ q with equal | ⟨j,equal⟩
  · subst q
    exact (not_lt_zero t smaller).elim
  · subst q
    obtain ⟨middle,atMiddle⟩ := Diagonal.existsLookup plan j
    have jInside : le j n := le_trans (.inl (lt_succ_self j)) within
    have step := built.2 j upper middle
      (lt_of_lt_of_le (lt_succ_self j) within) atUpper atMiddle
    exact step.2.grow
      (built.monotone (lt_succ.mp smaller) jInside atMiddle atLower)

/-- The bottom window is one challenge budget for all positive
source responses that arise at nonzero ranks in the plan. -/
theorem Plan.witnessBudget (built : Plan (Cover p) n start plan)
    (positive : lt (num 0) q) (within : le q n)
    (atUpper : Lookup plan q upper) (atBottom : Lookup plan (num 0) lower) :
    le (prefixWitnessLimit (S (add p upper))) lower :=
  (built.coverBelow positive within atUpper atBottom).1

#print axioms coverDefined
#print axioms coverExists
#print axioms build
#print axioms Plan.coverBelow
#print axioms Plan.witnessBudget
end LTF.RULES.RankTail.Windows
