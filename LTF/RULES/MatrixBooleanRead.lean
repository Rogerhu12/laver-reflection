import LTF.RULES.MatrixAliasAtoms
import LTF.RULES.MatrixShortImmediate

/-! Boolean readback at one actual matrix state. Both signs are read
separately; absence of a positive sign is never treated as a negative
one. Numeral representatives and all Boolean connectives use the same
Book, Lines, state and remaining interval. -/
namespace LTF.RULES.MatrixBooleanRead
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize)
open Heredity (Graded)
open Names (beta)
open Syntax (peak)
open MatrixAliases (Alias)
open MatrixOldNames (AtOld)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K R B v j i x k n m a c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {e : Edit P} {atom : M → M → M → Prop}
  {A Q : Prop}

/-- Soundness of each actual sign; no completeness clause is implicit. -/
def ReadAt (B v : M) (w : StateAt L P K j) (c : M) (A : Prop) :=
  (Positive B v c w → A) ∧ (Negative B v c w → ¬ A)

theorem ReadAt.congr {w : StateAt L P K j}
    (read : ReadAt B v w c A) (same : A ↔ Q) : ReadAt B v w c Q :=
  ⟨fun yes => same.mp (read.1 yes),fun no q => read.2 no (same.mpr q)⟩

variable {w : StateAt L P K (peak d)}
  (lines : Lines L e atom K R B v d)
  (hi : le (add R (S (S (peak d)))) H)
  (two : le (num 2) (peak d))
include lines hi

theorem negation (low : lt (opposite a) d)
    (read : ReadAt B v w a A) : ReadAt B v w (opposite a) (¬ A) := by
  have flipped := lines.flipped w low (wideOf hi low)
  refine ⟨fun yes => read.2 (flipped.1.mp yes),?_⟩
  intro no denied
  exact denied (read.1 (flipped.2.mp no))

include two in
theorem implication (low : lt (arrow a c) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (arrow a c))
    (left : ReadAt B v w a A) (right : ReadAt B v w c Q) :
    ReadAt B v w (arrow a c) (A → Q) := by
  have joined := MatrixShortImmediate.indicated lines hi two w low bound
  constructor
  · intro yes ha
    rcases joined.1.mp yes with no | yes
    · exact (left.2 no ha).elim
    exact right.1 yes
  · intro no good
    obtain ⟨yes,no⟩ := joined.2.mp no
    exact right.2 no (good (left.1 yes))

def conjunction (a c : M) := opposite (arrow a (opposite c))

include two in
theorem both (low : lt (conjunction a c) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (conjunction a c))
    (left : ReadAt B v w a A) (right : ReadAt B v w c Q) :
    ReadAt B v w (conjunction a c) (A ∧ Q) := by
  have innerLow : lt (arrow a (opposite c)) d :=
    lt_trans (Height.negSmall _) low
  have innerBound : MatrixCheckedRank.CodeBound (peak d) (arrow a (opposite c)) :=
    lt_trans (Height.negSmall _) bound
  have negativeRight := negation lines hi (argR innerLow) right
  have middle := implication lines hi two innerLow innerBound left negativeRight
  apply (negation lines hi low middle).congr
  constructor
  · intro denied
    have ha : A := Classical.byContradiction (fun no => denied (fun yes => (no yes).elim))
    have hq : Q := Classical.byContradiction (fun no => denied (fun _ => no))
    exact ⟨ha,hq⟩
  · exact fun yes no => no yes.1 yes.2

omit lines hi in
theorem excludeFalse (read : ReadAt B v w c A) (falseValue : ¬ A) :
    ¬ Positive B v c w := fun yes => falseValue (read.1 yes)

omit lines hi in
theorem excludeTrue (read : ReadAt B v w c A) (trueValue : A) :
    ¬ Negative B v c w := fun no => read.2 no trueValue

end LTF.RULES.MatrixBooleanRead

namespace LTF.RULES.MatrixBooleanRead
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize)
open Heredity (Graded)
open Names (beta)
open MatrixAliases (Alias)
open MatrixOldNames (AtOld)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K B v j i x k n m : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {U : M → M → Prop}
  {J : Scale L (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S K)}
  {w z : StateAt L (Env.slots (Heredity.Expiry.finite g p) d) K j}

variable (book : Book J U)
  (lines : Lines L (Env.edit (Heredity.Expiry.finite g p) d)
    (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (room : le (add (spanSize (S K)) j) H)
  (one : le (S (num 0)) j) (positive : lt (num 0) h)
include book lines room one positive

theorem oldEquality (low : lt (equal i x) d)
    (left : AtOld w i (beta n)) (right : AtOld w x (beta m)) :
    ReadAt B v w (equal i x) (n = m) :=
  ⟨(MatrixNumeralRead.equalRead book lines positive low left right).mp,
    MatrixNumeralRead.negativeEqual book lines positive room one low left right⟩

theorem oldMembership (low : lt (LTF.H.pack 1 [i,x]) d)
    (left : AtOld w i (beta n)) (right : AtOld w x (beta m)) :
    ReadAt B v w (LTF.H.pack 1 [i,x]) (lt n m) :=
  ⟨(MatrixNumeralRead.memberRead book lines positive low left right).mp,
    MatrixNumeralRead.negativeMember book lines positive room one low left right⟩

theorem aliasEquality (low : lt (equal i x) d) (link : Index w k)
    (left : Alias J w k i n) (right : Alias J w k x m)
    (path : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step (num 5) w z) :
    ReadAt B v w (equal i x) (n = m) := by
  obtain ⟨u,four,_⟩ := Frame.cut path (le_of_lt (num_lt.mpr (by decide : 4 < 5)))
  obtain ⟨t,two,_⟩ := Frame.cut path (le_of_lt (num_lt.mpr (by decide : 2 < 5)))
  exact ⟨MatrixAliasAtoms.equalPositive book lines room positive low link left right four,
    MatrixAliasAtoms.equalNegative book lines room positive one low link left right two⟩

theorem aliasMembership (low : lt (LTF.H.pack 1 [i,x]) d) (link : Index w k)
    (left : Alias J w k i n) (right : Alias J w k x m)
    (path : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step (num 5) w z) :
    ReadAt B v w (LTF.H.pack 1 [i,x]) (lt n m) := by
  obtain ⟨u,four,_⟩ := Frame.cut path (le_of_lt (num_lt.mpr (by decide : 4 < 5)))
  exact ⟨MatrixAliasAtoms.memberPositive book lines room positive low link left right four,
    MatrixAliasAtoms.memberNegative book lines room positive one low link left right path⟩

#print axioms negation
#print axioms implication
#print axioms both
#print axioms oldEquality
#print axioms oldMembership
#print axioms aliasEquality
#print axioms aliasMembership
end LTF.RULES.MatrixBooleanRead
