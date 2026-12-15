import LTF.RULES.ExtendibleTables
import LTF.H6.Free

/-! Forcing over prefixes that have continuations at every later cut.
Modus ponens extends only such a prefix. The consistency premise is
explicit and is not inferred for any proposed new mask semantics. -/
namespace LTF.RULES.ExtendibleForcing
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open ExtendibleTables
variable {M : Type} [Ops M] [IsPA M]
variable {P Q : M → M → Prop} {a b c k t p s e : M} {A B : Prop}

def Compatible (P : M → M → Prop) (k t : M) :=
  P k t ∧ Extendible P k t

def Forces (P : M → M → Prop) (c : M) (A : Prop) :=
  ∀ t, Compatible P (S c) t → (bit t c ↔ A)

theorem Compatible.restrict (closed : Closed P) (table : Compatible P k t)
    {l : M} (small : le l k) : Compatible P l t :=
  ⟨closed small table.1,ExtendibleTables.Extendible.restrict closed table.2 small⟩

theorem Compatible.atCode (closed : Closed P) (table : Compatible P k t)
    (small : lt c k) : Compatible P (S c) t :=
  Compatible.restrict (P := P) closed table (succ_le_of_lt small)

theorem Compatible.map (table : Compatible P k t)
    (use : ∀ k t, P k t → Q k t) : Compatible Q k t :=
  ⟨use k t table.1,table.2.map use⟩

theorem Forces.mono (forced : Forces Q c A)
    (use : ∀ k t, P k t → Q k t) : Forces P c A :=
  fun t table => forced t (table.map use)

theorem complete (dp : Definable₂ P) (closed : Closed P)
    (inhabited : ∀ k, ∃ t, P k t) (k : M) :
    ∃ t, Compatible P k t :=
  ExtendibleTables.complete dp closed inhabited k

theorem consistent (dp : Definable₂ P) (closed : Closed P)
    (inhabited : ∀ k, ∃ t, P k t)
    (yes : Forces P c True) (no : Forces P c False) : False := by
  obtain ⟨t,table⟩ := complete dp closed inhabited (S c)
  exact (no t table).mp ((yes t table).mpr trivial)

theorem negative (closed : Closed P)
    (laws : ∀ k t, P k t → Free.Laws k t)
    (forced : Forces P a A) : Forces P (negCode a) (¬ A) := by
  intro t table
  have smaller := Compatible.atCode (P := P) closed table
    (lt_trans (Choice.negSmall a) (lt_succ_self (negCode a)))
  exact ((laws _ _ table.1 _ (lt_succ_self _) a).1 rfl).trans
    (not_congr (forced t smaller))

theorem implication (closed : Closed P)
    (laws : ∀ k t, P k t → Free.Laws k t)
    (left : Forces P a A) (right : Forces P b B) :
    Forces P (atom 3 a b) (A → B) := by
  intro t table
  have atA := Compatible.atCode (P := P) closed table
    (lt_trans (Choice.leftSmall 3 a b) (lt_succ_self (atom 3 a b)))
  have atB := Compatible.atCode (P := P) closed table
    (lt_trans (Choice.rightSmall 3 a b) (lt_succ_self (atom 3 a b)))
  exact ((laws _ _ table.1 _ (lt_succ_self _) a).2 b rfl).trans
    (imp_congr (left t atA) (right t atB))

/-- The desired conclusion may have a shorter code than the major
premise. Continue its actual prefix before applying the two forces. -/
theorem modusPonens (dp : Definable₂ P) (closed : Closed P)
    (laws : ∀ k t, P k t → Free.Laws k t)
    (minor : Forces P a True) (major : Forces P (atom 3 a b) True) :
    Forces P b True := by
  intro t table
  refine ⟨fun _ => trivial,fun _ => ?_⟩
  obtain ⟨u,good,matching,stable⟩ :=
    ExtendibleTables.Extendible.extend dp closed table.2 (S (atom 3 a b))
  have extended : Compatible P (S (atom 3 a b)) u := ⟨good,stable⟩
  have left := (minor u (Compatible.atCode (P := P) closed extended
    (lt_trans (Choice.leftSmall 3 a b) (lt_succ_self (atom 3 a b))))).mpr trivial
  have implication := (major u extended).mpr trivial
  have right := ((laws _ _ good _ (lt_succ_self _) a).2 b rfl).mp implication left
  exact (matching b (lt_succ_self b)).mpr right

theorem fromOriginal
    (refines : ∀ k t, P k t → Free.Compatible p s k e t)
    (forced : Free.Forces p s c e A) : Forces P c A :=
  fun t table => forced t (refines _ _ table.1)

#print axioms complete
#print axioms consistent
#print axioms negative
#print axioms implication
#print axioms modusPonens
end LTF.RULES.ExtendibleForcing
