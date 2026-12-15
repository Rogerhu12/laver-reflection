import LTF.RULES.MatrixBooleanNumerals
import LTF.RULES.BooleanValue

/-! Actual numerical Boolean tables are constructed internally.
The QF readback keeps the real state, Book and assignment. -/
namespace LTF.RULES.MatrixBooleanTruth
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
  {s t h H l b d K B v i x k n m c assignment truth : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}

def AtomValue (assignment c : M) :=
  ∃ i x n m, Lookup assignment i n ∧ Lookup assignment x m ∧
    ((c = equal i x ∧ n = m) ∨ (c = LTF.H.pack 1 [i,x] ∧ lt n m))

theorem atomDefined (assignment : M) : Definable (AtomValue assignment) := by
  unfold Definable AtomValue equal LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply Assignment.dpLookup
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_const
    | apply dt_var

theorem equalityValue (left : Lookup assignment i n) (right : Lookup assignment x m) :
    AtomValue assignment (equal i x) ↔ n = m := by
  constructor
  · rintro ⟨j,k,a,b,first,last,⟨eq,value⟩|⟨eq,_⟩⟩
    · have firstName : i = j := (pair_inj (pair_inj eq).2).1
      have lastName : x = k := (pair_inj (pair_inj (pair_inj eq).2).2).1
      subst j k
      exact (Diagonal.unique first left).symm.trans
        (value.trans (Diagonal.unique last right))
    · have clash : (0 : Nat) = 1 := num_inj.mp (pair_inj eq).1
      cases clash
  · exact fun same => ⟨i,x,n,m,left,right,.inl ⟨rfl,same⟩⟩

theorem membershipValue (left : Lookup assignment i n) (right : Lookup assignment x m) :
    AtomValue assignment (LTF.H.pack 1 [i,x]) ↔ lt n m := by
  constructor
  · rintro ⟨j,k,a,b,first,last,⟨eq,_⟩|⟨eq,value⟩⟩
    · have clash : (1 : Nat) = 0 := num_inj.mp (pair_inj eq).1
      cases clash
    · have firstName : i = j := (pair_inj (pair_inj eq).2).1
      have lastName : x = k := (pair_inj (pair_inj (pair_inj eq).2).2).1
      subst j k
      rwa [Diagonal.unique first left,Diagonal.unique last right] at value
  · exact fun less => ⟨i,x,n,m,left,right,.inr ⟨rfl,less⟩⟩

def Value (assignment c : M) := BooleanValue.Truth (AtomValue assignment) c

theorem valueDefined (assignment : M) : Definable (Value assignment) :=
  BooleanValue.truthDef (atomDefined assignment)

theorem valueEquality (left : Lookup assignment i n) (right : Lookup assignment x m) :
    Value assignment (equal i x) ↔ n = m :=
  (BooleanValue.truthLeaf (atomDefined assignment) ⟨i,x,.inl rfl⟩).trans
    (equalityValue left right)

theorem valueMembership (left : Lookup assignment i n) (right : Lookup assignment x m) :
    Value assignment (LTF.H.pack 1 [i,x]) ↔ lt n m :=
  (BooleanValue.truthLeaf (atomDefined assignment) ⟨i,x,.inr (.inl rfl)⟩).trans
    (membershipValue left right)

theorem valueNegation (assignment c : M) :
    Value assignment (opposite c) ↔ ¬ Value assignment c :=
  BooleanValue.truthNegative (atomDefined assignment) c

theorem valueImplication (assignment a c : M) :
    Value assignment (arrow a c) ↔ (Value assignment a → Value assignment c) :=
  BooleanValue.truthImplication (atomDefined assignment) a c

theorem atoms (table : BooleanValue.Table (AtomValue assignment) d truth) :
    MatrixBooleanNumerals.AtomicTruth assignment truth d := by
  intro i x n m left right
  exact ⟨fun low =>
    (table.2 _ low (BooleanValue.leafTerminal ⟨i,x,.inl rfl⟩)).trans
      (equalityValue left right),
    fun low =>
    (table.2 _ low (BooleanValue.leafTerminal ⟨i,x,.inr (.inl rfl)⟩)).trans
      (membershipValue left right)⟩

variable {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {U : M → M → Prop}
  {J : Scale L (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S K)}
  {w z : StateAt L (Env.slots (Heredity.Expiry.finite g p) d) K (peak d)}

variable (book : Book J U)
  (lines : Lines L (Env.edit (Heredity.Expiry.finite g p) d)
    (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
  (two : le (num 2) (peak d)) (positive : lt (num 0) h)
include book lines hi two positive

theorem old {length : M}
    (path : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K (peak d)).Step length w z)
    (names : ∀ i n, lt i d → Lookup assignment i n → AtOld w i (beta n))
    (member : MatrixBooleanVisit.Form c)
    (low : lt c d) (bound : MatrixCheckedRank.CodeBound (peak d) c) :
    ReadAt B v w c (Value assignment c) := by
  obtain ⟨visit,hit,closed⟩ := member
  obtain ⟨truth,table⟩ := BooleanValue.complete (atomDefined assignment) d
  exact (MatrixBooleanNumerals.oldVisit book lines hi two positive path names
    closed table.1 (atoms table) hit low bound).congr (table.read low)

theorem aliases (link : Index w k)
    (path : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K (peak d)).Step (num 5) w z)
    (names : ∀ i n, lt i d → Lookup assignment i n → Alias J w k i n)
    (member : MatrixBooleanVisit.Form c)
    (low : lt c d) (bound : MatrixCheckedRank.CodeBound (peak d) c) :
    ReadAt B v w c (Value assignment c) := by
  obtain ⟨visit,hit,closed⟩ := member
  obtain ⟨truth,table⟩ := BooleanValue.complete (atomDefined assignment) d
  exact (MatrixBooleanNumerals.aliasVisit book lines hi two positive link path names
    closed table.1 (atoms table) hit low bound).congr (table.read low)

#print axioms atomDefined
#print axioms valueDefined
#print axioms atoms
#print axioms old
#print axioms aliases
end LTF.RULES.MatrixBooleanTruth
