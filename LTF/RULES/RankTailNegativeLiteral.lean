import LTF.RULES.RankTailTopCofactor

/-! A negative universal literal has an actual two-bit cofactor.
The surrounding cutoff is the literal's code, not the smaller body
cutoff. Source marks must be genuine leaves, as in every RankTail
mask. No satisfaction or rank reduction is assumed. -/
namespace LTF.RULES.CheckedTables
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]
variable {p s e t i a : M}

private theorem pairSecond {x y z : M} (small : lt y z) :
    lt (pair x y) (pair x z) :=
  mul_lt_mul_of_pos_left
    (succ_lt_succ (mul_lt_mul_of_pos_left small zero_lt_two))
    (two_pow_pos x)

private theorem twoThree : lt (num 2 : M) (num 3) := by
  rw [numeral 2]
  exact lt_succ_self _

private theorem twoFour : lt (num 2 : M) (num 4) := by
  rw [numeral 3]
  exact lt_trans twoThree (lt_succ_self _)

/-- A binary constructor containing a formula is larger than its
single negation. This is an arithmetic fact about the actual codes. -/
theorem negativeBelowLeft {tag : Nat} (large : lt (num 2 : M) (num tag))
    (x y : M) : lt (negCode x) (atom tag x y) :=
  pair_lt_pair large (pairSecond (pair_pos y (num 0)))

theorem negativeBelowRight {tag : Nat} (large : lt (num 2 : M) (num tag))
    (x y : M) : lt (negCode y) (atom tag x y) :=
  pair_lt_pair large (snd_lt_pair x (pair y (num 0)))

private theorem tagDifferent {tag other : Nat} {x y z w : M}
    (different : tag ≠ other) : atom tag x y ≠ atom other z w :=
  fun equal => different (num_inj.mp (pair_inj equal).1)

private theorem notNegative {tag : Nat} {x y z : M} (different : tag ≠ 2) :
    atom tag x y ≠ negCode z :=
  fun equal => different (num_inj.mp (pair_inj equal).1)

private theorem notUniversalNeg {x i a : M} : negCode x ≠ atom 4 i a := by
  intro equal
  have bad : (2 : Nat) = 4 := num_inj.mp (pair_inj equal).1
  omega

/-- Both altered bits are reconstructed by actual bounded
comprehension; every remaining bit is preserved. -/
theorem fillNegativeUniversal
    (table : Family p s e (S (negCode (atom 4 i a))) t)
    (unmarked : ¬ mark s (atom 4 i a) e)
    (notPositiveLiteral : ¬ mark p (negCode (atom 4 i a)) e)
    (body : bit t a) :
    ∃ u, Family p s e (S (negCode (atom 4 i a))) u ∧
      bit u (atom 4 i a) ∧ ¬ bit u (negCode (atom 4 i a)) ∧
      ∀ c, lt c (S (negCode (atom 4 i a))) →
        c ≠ atom 4 i a → c ≠ negCode (atom 4 i a) →
        (bit u c ↔ bit t c) := by
  let head := atom 4 i a
  let literal := negCode head
  have distinct : head ≠ literal :=
    notNegative (tag := 4) (by decide)
  have defined : Definable (fun c : M => (bit t c ∧ c ≠ literal) ∨ c = head) := by
    unfold Definable
    exact dp_or
      (dp_and (dp_bit (dt_const t) (dt_var 0))
        (dp_not (dp_eq (dt_var 0) (dt_const literal))))
      (dp_eq (dt_var 0) (dt_const head))
  obtain ⟨u,put,get⟩ := B.HeadCheck.table defined (S literal)
  have headSmall : lt head (S literal) :=
    lt_trans (Choice.negSmall head) (lt_succ_self _)
  have present : bit u head := put head headSmall (.inr rfl)
  have denied : ¬ bit u literal := by
    intro yes
    rcases get literal yes with old | equal
    · exact old.2 rfl
    · exact distinct equal.symm
  have same (c : M) (small : lt c (S literal))
      (notHead : c ≠ head) (notLiteral : c ≠ literal) : bit u c ↔ bit t c := by
    constructor
    · intro yes
      exact (get c yes).elim And.left (fun equal => (notHead equal).elim)
    · exact fun yes => put c small (.inl ⟨yes,notLiteral⟩)
  have childNotLiteral (c d : M) (child : lt d c) (small : lt c (S literal)) :
      d ≠ literal := by
    intro equal
    have lower := lt_of_lt_of_le child (lt_succ.mp small)
    exact lt_irrefl _ (equal ▸ lower)
  have laws : Free.Laws (S literal) u := by
    intro c small x
    constructor
    · intro equal
      subst c
      by_cases selected : x = head
      · subst x
        exact iff_of_false denied (fun no => no present)
      · have notLiteral : negCode x ≠ literal := by
          intro equal
          exact selected (pair_inj (pair_inj equal).2).1
        exact (same _ small notUniversalNeg notLiteral).trans
          (((table.1.1 _ small x).1 rfl).trans
            (not_congr (same x
              (lt_trans (Choice.negSmall x) small) selected
              (childNotLiteral _ x (Choice.negSmall x) small)).symm))
    · intro y equal
      subst c
      have xDifferent : x ≠ head := by
        intro equal
        have beyond : lt literal (atom 3 x y) := by
          change lt (negCode head) (atom 3 x y)
          rw [← equal]
          exact negativeBelowLeft twoThree x y
        exact not_lt_of_le (lt_succ.mp small) beyond
      have yDifferent : y ≠ head := by
        intro equal
        have beyond : lt literal (atom 3 x y) := by
          change lt (negCode head) (atom 3 x y)
          rw [← equal]
          exact negativeBelowRight twoThree x y
        exact not_lt_of_le (lt_succ.mp small) beyond
      exact (same _ small (tagDifferent (tag := 3) (other := 4) (by decide))
        (notNegative (tag := 3) (by decide))).trans
        (((table.1.1 _ small x).2 y rfl).trans
          (imp_congr
            (same x (lt_trans (Choice.leftSmall 3 x y) small) xDifferent
              (childNotLiteral _ x (Choice.leftSmall 3 x y) small)).symm
            (same y (lt_trans (Choice.rightSmall 3 x y) small) yDifferent
              (childNotLiteral _ y (Choice.rightSmall 3 x y) small)).symm))
  have assertions : ∀ c, lt c (S literal) → Free.Asserts p s c e (bit u c) := by
    intro c small
    constructor
    · intro yes
      exact put c small (.inl ⟨(table.1.2 c small).1 yes,
        fun equal => notPositiveLiteral (show mark p literal e from equal ▸ yes)⟩)
    · intro no yes
      rcases get c yes with old | equal
      · exact (table.1.2 c small).2 no old.1
      · exact unmarked (show mark s head e from equal ▸ no)
  refine ⟨u,⟨⟨laws,assertions⟩,?_,?_,?_,?_,?_⟩,present,denied,same⟩
  · intro x y b d small wf safe run
    exact (same _ small (tagDifferent (tag := 3) (other := 4) (by decide))
      (notNegative (tag := 3) (by decide))).mpr
        (table.2.1 x y b d small wf safe run)
  · intro x left right wfLeft wfRight fresh small
    exact (same _ small (tagDifferent (tag := 3) (other := 4) (by decide))
      (notNegative (tag := 3) (by decide))).mpr
        (table.2.2.1 x left right wfLeft wfRight fresh small)
  · intro x y b d small wf safe run
    exact (same _ small (tagDifferent (tag := 3) (other := 4) (by decide))
      (notNegative (tag := 3) (by decide))).mpr
        (table.2.2.2.1 x y b d small wf safe run)
  · intro x b wf small yes
    have bDifferent : b ≠ head := by
      intro equal
      have beyond : lt literal (atom 4 x b) := by
        change lt (negCode head) (atom 4 x b)
        rw [← equal]
        exact negativeBelowRight twoFour x b
      exact not_lt_of_le (lt_succ.mp small) beyond
    have bodySame := same b (lt_trans (Choice.rightSmall 4 x b) small)
      bDifferent (childNotLiteral _ b (Choice.rightSmall 4 x b) small)
    by_cases selected : atom 4 x b = head
    · have bodyEqual : b = a := (pair_inj (pair_inj (pair_inj selected).2).2).1
      exact bodySame.mpr (bodyEqual.symm ▸ body)
    · exact bodySame.mpr (table.2.2.2.2.1 x b wf small
        ((same _ small selected (notNegative (tag := 4) (by decide))).mp yes))
  · intro x small
    exact (same _ small (tagDifferent (tag := 0) (other := 4) (by decide))
      (notNegative (tag := 0) (by decide))).mpr
        (table.2.2.2.2.2 x small)

#print axioms fillNegativeUniversal
end LTF.RULES.CheckedTables

namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]
variable {p s e t i a : M}

/-- Unlike a freely false bit, a forced negative literal at its own
cutoff yields an actual negative source whenever its body is true
in an actual checked table. -/
theorem LocalForces.negativeLiteralOrigin
    (forced : LocalForces p s (negCode (atom 4 i a)) e True)
    (leaves : ∀ c, mark p c e → Free.Leaf c)
    (table : CheckedTables.Family p s e (S (negCode (atom 4 i a))) t)
    (body : bit t a) : mark s (atom 4 i a) e := by
  apply Classical.byContradiction
  intro absent
  have notLiteral : ¬ mark p (negCode (atom 4 i a)) e := by
    intro yes
    exact (leaves _ yes).notNeg rfl
  obtain ⟨u,replacement,_,no,_⟩ :=
    CheckedTables.fillNegativeUniversal table absent notLiteral body
  exact no ((forced u replacement).mpr trivial)

theorem LocalForces.negativeLiteralAlternative
    (forced : LocalForces p s (negCode (atom 4 i a)) e True)
    (leaves : ∀ c, mark p c e → Free.Leaf c) :
    mark s (atom 4 i a) e ∨
      ∀ t, CheckedTables.Family p s e (S (negCode (atom 4 i a))) t → ¬ bit t a := by
  by_cases negative : mark s (atom 4 i a) e
  · exact .inl negative
  · exact .inr (fun t table body => negative (forced.negativeLiteralOrigin leaves table body))

#print axioms LocalForces.negativeLiteralOrigin
#print axioms LocalForces.negativeLiteralAlternative
end LTF.RULES.RankTail
