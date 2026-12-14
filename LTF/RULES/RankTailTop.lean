import LTF.RULES.RankTail

/-! Changing the final universal bit of an actual checked table.
Every raw axiom has an implication or equality at its root, and
every Boolean child has smaller code. Setting the final universal
bit false therefore preserves all laws, including the WF self law.
This is a construction from an existing table, not a completion
assumption for arbitrary new masks. -/
namespace LTF.RULES.CheckedTables
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]
variable {p s e t i a c : M}

private theorem belowTop (small : lt c (S (atom 4 i a)))
    (different : c ≠ atom 4 i a) : lt c (atom 4 i a) := by
  rcases lt_succ.mp small with less | equal
  · exact less
  · exact (different equal).elim

private theorem atomDifferent {tag : Nat} {x y : M} (different : tag ≠ 4) :
    atom tag x y ≠ atom 4 i a :=
  fun equal => different (num_inj.mp (pair_inj equal).1)

private theorem negDifferent {x : M} : negCode x ≠ atom 4 i a := by
  intro equal
  have clash : (2 : Nat) = 4 := num_inj.mp (pair_inj equal).1
  omega

/-- The replacement agrees at every lower code and retains every
actual raw-rule field of the input table. -/
theorem clearTopUniversal
    (table : Family p s e (S (atom 4 i a)) t)
    (unmarked : ¬ mark p (atom 4 i a) e) :
    ∃ u, Family p s e (S (atom 4 i a)) u ∧
      ¬ bit u (atom 4 i a) ∧
      ∀ c, lt c (atom 4 i a) → (bit u c ↔ bit t c) := by
  have defined : Definable (fun c : M => bit t c ∧ c ≠ atom 4 i a) := by
    unfold Definable
    exact dp_and (dp_bit (dt_const t) (dt_var 0))
      (dp_not (dp_eq (dt_var 0) (dt_const (atom 4 i a))))
  obtain ⟨u,put,get⟩ := B.HeadCheck.table defined (S (atom 4 i a))
  have absent : ¬ bit u (atom 4 i a) :=
    fun yes => (get _ yes).2 rfl
  have same (c : M) (low : lt c (atom 4 i a)) : bit u c ↔ bit t c :=
    ⟨fun yes => (get c yes).1,
      fun yes => put c (lt_trans low (lt_succ_self _))
        ⟨yes,fun equal => lt_irrefl _ (equal ▸ low)⟩⟩
  have laws : Free.Laws (S (atom 4 i a)) u := by
    intro c small x
    constructor
    · intro equal
      subst c
      have lower := belowTop small negDifferent
      exact (same _ lower).trans
        (((table.1.1 _ small x).1 rfl).trans
          (not_congr (same x (lt_trans (Choice.negSmall x) lower)).symm))
    · intro y equal
      subst c
      have lower := belowTop small (atomDifferent (tag := 3) (by decide))
      exact (same _ lower).trans
        (((table.1.1 _ small x).2 y rfl).trans
          (imp_congr
            (same x (lt_trans (Choice.leftSmall 3 x y) lower)).symm
            (same y (lt_trans (Choice.rightSmall 3 x y) lower)).symm))
  have assertions : ∀ c, lt c (S (atom 4 i a)) → Free.Asserts p s c e (bit u c) := by
    intro c small
    constructor
    · intro yes
      exact put c small ⟨(table.1.2 c small).1 yes,
        fun equal => unmarked (equal ▸ yes)⟩
    · intro no yes
      exact (table.1.2 c small).2 no (get c yes).1
  refine ⟨u,⟨⟨laws,assertions⟩,?_,?_,?_,?_,?_⟩,absent,same⟩
  · intro x y body d small wf safe run
    exact (same _ (belowTop small (atomDifferent (tag := 3) (by decide)))).mpr
      (table.2.1 x y body d small wf safe run)
  · intro x left right wfLeft wfRight fresh small
    exact (same _ (belowTop small (atomDifferent (tag := 3) (by decide)))).mpr
      (table.2.2.1 x left right wfLeft wfRight fresh small)
  · intro x y body d small wf safe run
    exact (same _ (belowTop small (atomDifferent (tag := 3) (by decide)))).mpr
      (table.2.2.2.1 x y body d small wf safe run)
  · intro x body wf small yes
    have lower := belowTop small (fun equal => absent (equal ▸ yes))
    exact (same body (lt_trans (Choice.rightSmall 4 x body) lower)).mpr
      (table.2.2.2.2.1 x body wf small ((same _ lower).mp yes))
  · intro x small
    exact (same _ (belowTop small (atomDifferent (tag := 0) (by decide)))).mpr
      (table.2.2.2.2.2 x small)

#print axioms clearTopUniversal
end LTF.RULES.CheckedTables

namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {p s e t i a : M}

/-- Only positivity has this mark inversion. A negative universal
may instead be forced by the checked self rule and a false body. -/
theorem LocalForces.universalOrigin
    (forced : LocalForces p s (atom 4 i a) e True)
    (table : CheckedTables.Family p s e (S (atom 4 i a)) t) :
    mark p (atom 4 i a) e := by
  apply Classical.byContradiction
  intro absent
  obtain ⟨u,replacement,no,_⟩ := CheckedTables.clearTopUniversal table absent
  exact no ((forced u replacement).mpr trivial)

#print axioms LocalForces.universalOrigin
end LTF.RULES.RankTail
