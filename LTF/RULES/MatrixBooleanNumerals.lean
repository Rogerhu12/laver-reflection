import LTF.RULES.MatrixBooleanVisit

/-! Consume the internal Boolean visit with the real old names or
the real guarded numeral representatives. The numerical truth table
and arithmetic lookup assignment are explicit. No variable is silently
identified with a numeral representative. -/
namespace LTF.RULES.MatrixBooleanNumerals
open LTF.A.Model LTF.LA2.Checker LTF.H6 LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize)
open Heredity (Graded)
open Names (beta)
open Syntax (peak)
open Diagonal (Lookup)
open MatrixAliases (Alias)
open MatrixOldNames (AtOld)
open MatrixBooleanRead (ReadAt)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K B v i x k n m c table truth assignment : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {U : M → M → Prop}
  {J : Scale L (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S K)}
  {w z : StateAt L (Env.slots (Heredity.Expiry.finite g p) d) K (peak d)}

def AtomicTruth (assignment truth d : M) :=
  ∀ i x n m, Lookup assignment i n → Lookup assignment x m →
    (lt (equal i x) d → (bit truth (equal i x) ↔ n = m)) ∧
    (lt (LTF.H.pack 1 [i,x]) d → (bit truth (LTF.H.pack 1 [i,x]) ↔ lt n m))

private theorem leftName {i x : M} {tag : Nat}
    (low : lt (LTF.H.pack tag [i,x]) d) : lt i d :=
  lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) low

private theorem rightName {i x : M} {tag : Nat}
    (low : lt (LTF.H.pack tag [i,x]) d) : lt x d :=
  lt_trans (lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)) low

variable (book : Book J U)
  (lines : Lines L (Env.edit (Heredity.Expiry.finite g p) d)
    (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
  (two : le (num 2) (peak d)) (positive : lt (num 0) h)
include book lines hi two positive

private theorem room : le (add (spanSize (S K)) (peak d)) H :=
  le_trans (add_le_add_left
    (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) (spanSize (S K))) hi

private theorem one : le (S (num 0)) (peak d) := by
  rw [← numeral 0]
  exact le_trans (le_of_lt (num_lt.mpr (by decide : 1 < 2))) two

theorem oldVisit {length : M}
    (path : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K (peak d)).Step length w z)
    (names : ∀ i n, lt i d → Lookup assignment i n → AtOld w i (beta n))
    (closed : MatrixBooleanVisit.Closed table)
    (laws : Free.Laws d truth) (atoms : AtomicTruth assignment truth d)
    (hit : mark table c (num 0)) (low : lt c d)
    (bound : MatrixCheckedRank.CodeBound (peak d) c) :
    ReadAt B v w c (bit truth c) := by
  apply MatrixBooleanVisit.visit lines hi two path closed laws _ hit low bound
  intro a present shape small coded
  obtain ⟨i,x,rfl|rfl⟩ := shape
  · obtain ⟨n,left⟩ := Diagonal.existsLookup assignment i
    obtain ⟨m,right⟩ := Diagonal.existsLookup assignment x
    exact (MatrixBooleanRead.oldEquality book lines
      (room book lines hi two positive) (one book lines hi two positive) positive small
      (names i n (leftName small) left) (names x m (rightName small) right)).congr
        ((atoms i x n m left right).1 small).symm
  · obtain ⟨n,left⟩ := Diagonal.existsLookup assignment i
    obtain ⟨m,right⟩ := Diagonal.existsLookup assignment x
    exact (MatrixBooleanRead.oldMembership book lines
      (room book lines hi two positive) (one book lines hi two positive) positive small
      (names i n (leftName small) left) (names x m (rightName small) right)).congr
        ((atoms i x n m left right).2 small).symm

theorem aliasVisit (link : Index w k)
    (path : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K (peak d)).Step (num 5) w z)
    (names : ∀ i n, lt i d → Lookup assignment i n → Alias J w k i n)
    (closed : MatrixBooleanVisit.Closed table)
    (laws : Free.Laws d truth) (atoms : AtomicTruth assignment truth d)
    (hit : mark table c (num 0)) (low : lt c d)
    (bound : MatrixCheckedRank.CodeBound (peak d) c) :
    ReadAt B v w c (bit truth c) := by
  apply MatrixBooleanVisit.visit lines hi two path closed laws _ hit low bound
  intro a present shape small coded
  obtain ⟨i,x,rfl|rfl⟩ := shape
  · obtain ⟨n,left⟩ := Diagonal.existsLookup assignment i
    obtain ⟨m,right⟩ := Diagonal.existsLookup assignment x
    exact (MatrixBooleanRead.aliasEquality book lines
      (room book lines hi two positive) (one book lines hi two positive) positive small link
      (names i n (leftName small) left) (names x m (rightName small) right) path).congr
        ((atoms i x n m left right).1 small).symm
  · obtain ⟨n,left⟩ := Diagonal.existsLookup assignment i
    obtain ⟨m,right⟩ := Diagonal.existsLookup assignment x
    exact (MatrixBooleanRead.aliasMembership book lines
      (room book lines hi two positive) (one book lines hi two positive) positive small link
      (names i n (leftName small) left) (names x m (rightName small) right) path).congr
        ((atoms i x n m left right).2 small).symm

#print axioms oldVisit
#print axioms aliasVisit
end LTF.RULES.MatrixBooleanNumerals
