import LTF.TOP3.MatrixChange
import LTF.TOP3.RegisterSource

/-! A literal or an enclosed register successor that does not
use a given free variable is independent of its assigned value,
at every stack index. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (Off Rename slots edit)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {C : Chain T h H l X}
  {Y : M → M → Prop} {z r : M}

open LTF.B (Fm nm nm_free succAt succAt_free)
open LTF.B.Internal (expr)
open LTF.B.HeadCheck (Runs satGraph numCons)
open LTF.TOP3.Register (Has enclose)

def Independent (L : Series T h H l) (p : Env.Finite P b) (d K R B v x a : M) :=
  lt a d → Corresponds L (slots p d) K R B v (Off d b x) a a

private theorem wfLiteral (a : Fm) : WF (num a.code : M) :=
  (satGraph (M := M) Fin.elim0 LTF.B.Raw.wf (.num a.code) (.num 1)).mp
    (sound (LTF.B.Raw.wf.ground (LTF.B.Raw.wf_code a)) Fin.elim0)

private theorem absentLiteral {i : Nat} {a : Fm} (q : a.free i = false) :
    Absent (num i : M) (num a.code) := by
  have eq : LTF.B.Raw.free.run (LTF.B.cons i a.code) = 0 := by
    rw [LTF.B.Raw.free_code,q] <;> rfl
  have r := (satGraph (M := M) Fin.elim0 LTF.B.Raw.free (.num (LTF.B.cons i a.code)) (.num 0)).mp
    (sound (LTF.B.Raw.free.ground eq) Fin.elim0)
  change Runs LTF.B.Raw.free (num (LTF.B.cons i a.code) : M) (num 0) at r
  rw [numCons] at r
  exact r

variable (g : Lines C.series (edit p d) (atomAt C.series raw U d b) K R B v d)
  (hi : le (add R (S (S (Syntax.peak d)))) H)
include g hi


theorem literalBy {i : Nat} {a : Fm} (q : a.free i = false) :
    Independent C.series p d K R B v (num i) (num a.code) :=
  fun h => noMentionBy (C := C) g hi _ _ h (wfLiteral a) (Run.quiet (absentLiteral q))

omit hi in
theorem indNegBy (u : Independent C.series p d K R B v x a) :
    Independent C.series p d K R B v x (opposite a) :=
  fun h => pairFlip g h h (u (lt_trans (Height.negSmall _) h))

theorem indImpBy (u : Independent C.series p d K R B v x a) (w : Independent C.series p d K R B v x y) :
    Independent C.series p d K R B v x (arrow a y) :=
  fun h => twinArrow g hi h h (u (argL h)) (w (argR h))

theorem indBindBy (w : M) (u : x ≠ w → Independent C.series p d K R B v x a) :
    Independent C.series p d K R B v x (quant w a) := by
  intro h
  by_cases e : x = w
  · subst w
    exact twinShadow g hi h
  exact twinOff g hi h (u e (subLow h))

theorem successorBy {i z j : Nat} (fresh : z ≠ j)
    (use : z ≠ i → Independent C.series p d K R B v (num z) a) :
    Independent C.series p d K R B v (num z) (enclose i a (num (succAt i j).code)) := by
  apply indNegBy (C := C) g
  apply indBindBy (C := C) g hi
  intro n
  have ne : z ≠ i := fun e => n (congrArg num e)
  exact indImpBy (C := C) g hi (use ne) (indNegBy (C := C) g (literalBy (C := C) g hi (succAt_free ne fresh)))

#print axioms successorBy
end LTF.TOP3.Command.Age.Matrix
