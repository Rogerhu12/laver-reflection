import LTF.RULES.CheckedTables
import LTF.RULES.ExtendibleForcing

/-! Forcing over the actual extendible checked-table family.
Only extendible prefixes are continued; consistency is discharged
from original Live support and admissibility. No new mask coherence
or generalization theorem is assumed. -/
namespace LTF.RULES.CheckedForcing
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart negCode)
open Tower (names selector)
open CheckedTables (Family)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s u v e a b c k t : M} {A B : Prop}

def Compatible (p s k e t : M) :=
  ExtendibleForcing.Compatible (Family p s e) k t

def Forces (p s c e : M) (A : Prop) :=
  ExtendibleForcing.Forces (Family p s e) c A

theorem compatibleDefined (p s e : M) :
    Definable₂ (fun k t => Compatible p s k e t) := by
  unfold Definable₂ Compatible ExtendibleForcing.Compatible
  exact dp_and
    (app₂ (CheckedTables.defined p s e) (dt_var 0) (dt_var 1))
    (app₂ (ExtendibleTables.defined (CheckedTables.defined p s e))
      (dt_var 0) (dt_var 1))

theorem Compatible.original (table : Compatible p s k e t) :
    Free.Compatible p s k e t := table.1.1

theorem Compatible.atCode (table : Compatible p s k e t) (small : lt c k) :
    Compatible p s (S c) e t :=
  ExtendibleForcing.Compatible.atCode CheckedTables.closed table small

theorem Compatible.extend (table : Compatible p s k e t) (cut : M) :
    ∃ u, Compatible p s cut e u ∧ ExtendibleTables.Prefix k t u := by
  obtain ⟨u,good,matching,stable⟩ := CheckedTables.extendPrefix table.2 cut
  exact ⟨u,⟨good,stable⟩,matching⟩

theorem complete (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, Compatible p s cut e t :=
  CheckedTables.complete old admitted cut

theorem fromOriginal (forced : Free.Forces p s c e A) : Forces p s c e A :=
  ExtendibleForcing.fromOriginal (fun _ _ table => table.1) forced

theorem Forces.mono (forced : Forces u v c e A) (keep : Free.Includes u v p s) :
    Forces p s c e A :=
  ExtendibleForcing.Forces.mono forced (fun _ _ table => table.pull keep)

theorem consistent (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e)
    (yes : Forces p s c e True) (no : Forces p s c e False) : False :=
  ExtendibleForcing.consistent (CheckedTables.defined p s e) CheckedTables.closed
    (CheckedTables.inhabited old admitted) yes no

theorem negative (forced : Forces p s a e A) :
    Forces p s (negCode a) e (¬ A) :=
  ExtendibleForcing.negative CheckedTables.closed (fun _ _ table => table.1.1) forced

theorem implication (left : Forces p s a e A) (right : Forces p s b e B) :
    Forces p s (atom 3 a b) e (A → B) :=
  ExtendibleForcing.implication CheckedTables.closed
    (fun _ _ table => table.1.1) left right

theorem modusPonens (minor : Forces p s a e True)
    (major : Forces p s (atom 3 a b) e True) : Forces p s b e True :=
  ExtendibleForcing.modusPonens (CheckedTables.defined p s e) CheckedTables.closed
    (fun _ _ table => table.1.1) minor major

/-- Every actual raw logical case is forced by each original support.
Nonempty compatible prefixes still require the proved Live input. -/
theorem rawRule {o : M} (checked : LA2.Checker.Cases o c) :
    Forces p s c e True := by
  intro t table
  exact iff_of_true (table.1.logical checked (lt_succ_self c)) trivial

theorem selfInstance {x : M} (wf : LA2.Checker.WF a) :
    Forces p s (atom 3 (atom 4 x a) a) e True := by
  intro t table
  have headSmall := lt_trans (Choice.leftSmall 3 (atom 4 x a) a)
    (lt_succ_self (atom 3 (atom 4 x a) a))
  apply iff_of_true
  · apply ((table.1.1.1 _ (lt_succ_self _) (atom 4 x a)).2 a rfl).mpr
    exact table.1.2.2.2.2.1 x a wf headSmall
  · trivial

/-- Inversion also continues the same extendible prefix. A fresh
independent completion would not suffice for these conclusions. -/
theorem negativeOfNeg (forced : Forces p s (negCode c) e True) :
    Forces p s c e False := by
  intro t table
  obtain ⟨u,full,matching⟩ := Compatible.extend table (S (negCode c))
  exact iff_of_false
    (fun yes => ((Compatible.original full).neg (lt_succ_self _)).mp
      ((forced u full).mpr trivial) ((matching c (lt_succ_self c)).mp yes)) id

theorem positiveOfNeg (forced : Forces p s (negCode c) e False) :
    Forces p s c e True := by
  intro t table
  apply iff_of_true
  · obtain ⟨u,full,matching⟩ := Compatible.extend table (S (negCode c))
    apply (matching c (lt_succ_self c)).mpr
    apply Classical.byContradiction
    intro no
    exact (forced u full).mp (((Compatible.original full).neg (lt_succ_self _)).mpr no)
  · trivial

theorem sides (forced : Forces p s (atom 3 a b) e False) :
    Forces p s a e True ∧ Forces p s b e False := by
  constructor
  · intro t table
    apply iff_of_true
    · obtain ⟨u,full,matching⟩ := Compatible.extend table (S (atom 3 a b))
      apply (matching a (lt_succ_self a)).mpr
      apply Classical.byContradiction
      intro no
      exact (forced u full).mp
        (((Compatible.original full).imp (lt_succ_self _)).mpr (fun yes => (no yes).elim))
    · trivial
  · intro t table
    obtain ⟨u,full,matching⟩ := Compatible.extend table (S (atom 3 a b))
    exact iff_of_false (fun yes => (forced u full).mp
      (((Compatible.original full).imp (lt_succ_self _)).mpr
        (fun _ => (matching b (lt_succ_self b)).mp yes))) id

#print axioms compatibleDefined
#print axioms complete
#print axioms consistent
#print axioms modusPonens
#print axioms rawRule
#print axioms selfInstance
#print axioms sides
end LTF.RULES.CheckedForcing
