import LTF.RULES.RankTailTop

/-! A forced negative universal has an exact finite cofactor at its
own prefix. If the source does not assert it negatively, its body
must be false in every table at that same prefix. The construction
does not extend an arbitrary shorter table and does not infer a
counterexample from a freely chosen false universal bit. -/
namespace LTF.RULES.CheckedTables
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]
variable {p s e t i a c : M}

private theorem lowerThanTop (small : lt c (S (atom 4 i a)))
    (different : c ≠ atom 4 i a) : lt c (atom 4 i a) := by
  rcases lt_succ.mp small with less | equal
  · exact less
  · exact (different equal).elim

private theorem differentTag {tag : Nat} {x y : M} (different : tag ≠ 4) :
    atom tag x y ≠ atom 4 i a :=
  fun equal => different (num_inj.mp (pair_inj equal).1)

private theorem differentNeg {x : M} : negCode x ≠ atom 4 i a := by
  intro equal
  have clash : (2 : Nat) = 4 := num_inj.mp (pair_inj equal).1
  omega

/-- This modification preserves every smaller bit and all six
fields of the actual checked table. Its only additional obligations
are the negative source at the changed point and its actual body. -/
theorem fillTopUniversal
    (table : Family p s e (S (atom 4 i a)) t)
    (unmarked : ¬ mark s (atom 4 i a) e)
    (body : bit t a) :
    ∃ u, Family p s e (S (atom 4 i a)) u ∧
      bit u (atom 4 i a) ∧
      ∀ c, lt c (atom 4 i a) → (bit u c ↔ bit t c) := by
  have defined : Definable (fun c : M => bit t c ∨ c = atom 4 i a) := by
    unfold Definable
    exact dp_or (dp_bit (dt_const t) (dt_var 0))
      (dp_eq (dt_var 0) (dt_const (atom 4 i a)))
  obtain ⟨u,put,get⟩ := B.HeadCheck.table defined (S (atom 4 i a))
  have present : bit u (atom 4 i a) :=
    put _ (lt_succ_self _) (.inr rfl)
  have same (c : M) (low : lt c (atom 4 i a)) : bit u c ↔ bit t c := by
    constructor
    · intro yes
      rcases get c yes with old | equal
      · exact old
      · exact (lt_irrefl _ (equal ▸ low)).elim
    · exact fun yes => put c (lt_trans low (lt_succ_self _)) (.inl yes)
  have laws : Free.Laws (S (atom 4 i a)) u := by
    intro c small x
    constructor
    · intro equal
      subst c
      have lower := lowerThanTop small differentNeg
      exact (same _ lower).trans
        (((table.1.1 _ small x).1 rfl).trans
          (not_congr (same x (lt_trans (Choice.negSmall x) lower)).symm))
    · intro y equal
      subst c
      have lower := lowerThanTop small (differentTag (tag := 3) (by decide))
      exact (same _ lower).trans
        (((table.1.1 _ small x).2 y rfl).trans
          (imp_congr
            (same x (lt_trans (Choice.leftSmall 3 x y) lower)).symm
            (same y (lt_trans (Choice.rightSmall 3 x y) lower)).symm))
  have assertions : ∀ c, lt c (S (atom 4 i a)) →
      Free.Asserts p s c e (bit u c) := by
    intro c small
    constructor
    · exact fun yes => put c small (.inl ((table.1.2 c small).1 yes))
    · intro no yes
      rcases get c yes with old | equal
      · exact (table.1.2 c small).2 no old
      · exact unmarked (equal ▸ no)
  refine ⟨u,⟨⟨laws,assertions⟩,?_,?_,?_,?_,?_⟩,present,same⟩
  · intro x y b d small wf safe run
    exact (same _ (lowerThanTop small (differentTag (tag := 3) (by decide)))).mpr
      (table.2.1 x y b d small wf safe run)
  · intro x left right wfLeft wfRight fresh small
    exact (same _ (lowerThanTop small (differentTag (tag := 3) (by decide)))).mpr
      (table.2.2.1 x left right wfLeft wfRight fresh small)
  · intro x y b d small wf safe run
    exact (same _ (lowerThanTop small (differentTag (tag := 3) (by decide)))).mpr
      (table.2.2.2.1 x y b d small wf safe run)
  · intro x b wf small yes
    by_cases equal : atom 4 x b = atom 4 i a
    · have bodyEqual : b = a := (pair_inj (pair_inj (pair_inj equal).2).2).1
      subst b
      exact (same a (Choice.rightSmall 4 i a)).mpr body
    · have lower := lowerThanTop small equal
      exact (same b (lt_trans (Choice.rightSmall 4 x b) lower)).mpr
        (table.2.2.2.2.1 x b wf small ((same _ lower).mp yes))
  · intro x small
    exact (same _ (lowerThanTop small (differentTag (tag := 0) (by decide)))).mpr
      (table.2.2.2.2.2 x small)

#print axioms fillTopUniversal
end LTF.RULES.CheckedTables

namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {p s e t i a : M}

/-- A genuine negative force plus a true body in one actual table
must come from an actual negative source at this point. -/
theorem LocalForces.negativeUniversalOrigin
    (forced : LocalForces p s (atom 4 i a) e False)
    (table : CheckedTables.Family p s e (S (atom 4 i a)) t)
    (body : bit t a) : mark s (atom 4 i a) e := by
  apply Classical.byContradiction
  intro absent
  obtain ⟨u,replacement,yes,_⟩ :=
    CheckedTables.fillTopUniversal table absent body
  exact (forced u replacement).mp yes

/-- The cofactor retains the original universal cutoff. In
particular, it does not assert lower-rank support or a new negative
binder certificate. -/
theorem LocalForces.unmarkedUniversalFalse
    (wf : WF a) (unmarked : ¬ mark s (atom 4 i a) e) :
    LocalForces p s (atom 4 i a) e False ↔
      ∀ t, CheckedTables.Family p s e (S (atom 4 i a)) t → ¬ bit t a := by
  constructor
  · intro forced t table body
    exact unmarked (forced.negativeUniversalOrigin table body)
  · intro bodies t table
    exact iff_of_false
      (fun yes => bodies t table
        (table.2.2.2.2.1 i a wf (lt_succ_self _) yes)) id

#print axioms LocalForces.negativeUniversalOrigin
#print axioms LocalForces.unmarkedUniversalFalse
end LTF.RULES.RankTail
