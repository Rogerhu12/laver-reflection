import LTF.RULES.MatrixShortTransport
import LTF.TOP3.MatrixEquality

/-! Every actual logical origin is paid on the peak carrier.  The
replacement case executes its checked substitution and compares the
two resulting assignments in the same book.  The interval is the
unchanged logical stage cost used by the full-time compressed proof. -/
namespace LTF.RULES.MatrixShortEquality
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References
open Env (slots edit)
open Relative (Scale Look spanSize)
open Heredity (Rows)
open Syntax (peak width)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l a b x y K B v d X c u i : M}
  {T : Table s t} {P : Slots T h M}
  {raw : M → M → M → Prop} {U : M → M → Prop}
  {p : Env.Finite P b} {C : Chain T h H l X}
  {E : Rows P raw} {A : Look P raw}
  {I : Scale C.series E A (S K)}
  (book : Book I U)
  (g : Lines C.series (edit p d) (atomAt C.series raw U d b)
    K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
  (two : le (num 2) (peak d))
include book g hi two

theorem equalityWidth (low : lt (arrow (equal x y) (arrow a u)) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (arrow (equal x y) (arrow a u)))
    (wf : WF a) :
    MatrixShortCloses.ClosesAt I p d B v (width (S (add (peak d) (peak d)))) a := by
  have size := (Syntax.smallerArrow (Syntax.smallerArrow
    (lt_trans low (Syntax.peakBound d))).2).1
  exact MatrixShortTransport.layered (C := C) book g hi two a u _ size
    (argR low) (argR bound) wf

theorem equalityPaid (low : lt (arrow (equal x y) (arrow a u)) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (arrow (equal x y) (arrow a u)))
    (wf : WF a) :
    MatrixShortCloses.ClosesAt I p d B v (stages d) a := by
  apply (equalityWidth (C := C) book g hi two low bound wf).later
  refine le_trans ?_ (widthFits (add (peak d) (peak d)))
  rw [Syntax.widthNext (S (add (peak d) (peak d)))]
  exact le_add_right ..

theorem replacementPaid (low : lt c d)
    (bound : MatrixCheckedRank.CodeBound (peak d) c) (rule : Replacement c) :
    RateCost C.series p K (peak d) d B v (stages d) c := by
  refine ⟨low,?_⟩
  obtain ⟨x,y,a,u,rfl,wf,safe,sub⟩ := rule
  intro w t path no
  obtain ⟨eq,tail⟩ := (MatrixShortImmediate.indicated g hi two w low bound).2.mp no
  obtain ⟨yes,bad⟩ :=
    (MatrixShortImmediate.indicated g hi two w (argR low) (argR bound)).2.mp tail
  have names := namesLow (argL low)
  obtain ⟨z,change,rename,neg⟩ := MatrixShortSource.negativeRename (C := C) g hi
    names.1 names.2 (argL (argR low)) (argR (argR low)) wf safe sub w bad
  exact equalityPaid (C := C) book g hi two low bound wf w z t
    (Joint.ofRename book g (argL low) eq change rename) path yes neg

/-- Raw and compiled logical origins of the actual host tape, with
the actual singleton check retained throughout. -/
theorem logicalPaid (small : lt i (num 7)) (hit : Wire.Occurs d c (pair i u))
    (checked : Checked (singleton c (pair i u)) c) :
    RateCost C.series p K (peak d) d B v (stages d) c := by
  have low := lt_of_lt_of_le (Wire.checkedLow checked) (belowHost hit)
  have bound := MatrixShortSource.occurrenceBound hit checked
  refine ⟨low,?_⟩
  intro w t path no
  have rule := MatrixShortSource.logicalCases (C := C) w book g hi two small hit checked no
  exact (replacementPaid (C := C) book g hi two low bound rule).2 w t path no

#print axioms equalityWidth
#print axioms equalityPaid
#print axioms replacementPaid
#print axioms logicalPaid
end LTF.RULES.MatrixShortEquality
