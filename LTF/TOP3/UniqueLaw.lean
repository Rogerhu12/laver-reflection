import LTF.TOP3.UniqueFresh
import LTF.TOP3.UniqueDrop

/-! Read the literal uniqueness subformula of replacement. The
matrix is an arbitrary internal formula. Its single transport
requirement is freshness at the extra variable. -/
namespace LTF.TOP3.Command.Heredity.Unique
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale Look Relation Trace)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k x y z n m r l H d a : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {p : Env.Finite P b} {raw : M → M → M → Prop}
  {R : Rows P raw} {K : Look P raw} {J : Scale L R K m}
  {w u v o : Point L (Env.slots p d)}
  {A B D : Test (Point.frame L (Env.slots p d))}
  {f : M → Sign (Point.frame L (Env.slots p d))}

def identify (a i : M) := conj (equal i (num 1)) (limit a i)
def witness (a i : M) := conj a (existsC i (identify a i))
def uniqueCode (a i : M) := existsC (num 1) (witness a i)

theorem collision (lo : le n m) (read : Reads J n f i)
    (ne : i ≠ num 1)
    (g : Logic d (Test.top _) f (Env.edit p d).under)
    (fresh : Unchanged (Test.top _) ((Env.edit p d).under i) (f a))
    (low : lt (uniqueCode a i) d) :
    Closes (num 20) ((disagreement (J.mem n) (J.forbid lo) (f a).pos).both
      (f (uniqueCode a i)).pos) := by
  have l₁ := (exLow low).2
  have l₂ := (conjLow l₁).2
  have small := (exLow l₂).1
  have l₃ := (exLow l₂).2
  have l₄ := (conjLow l₃).2
  apply everyEdit (n := 17) g low
  · intro w u e t
    exact transfer e t
  apply rightOnly (n := 14) g l₁
  apply everyEdit (n := 11) g l₂
  · intro w u e t
    exact editOther ne small fresh e t
  apply rightOnly (n := 8) g l₃
  intro w v e test
  exact notLimit lo read small ne g l₄ e test

theorem rejectOnly (lo : le n m) (read : Reads J n f i)
    (ne : i ≠ num 1)
    (g : Logic d (Test.top _) f (Env.edit p d).under)
    (fresh : Unchanged (Test.top _) ((Env.edit p d).under i) (f a))
    (low : lt (uniqueCode a i) d)
    (e : Point.Step (num 21) w v)
    (yes : disagreement (J.mem n) (J.forbid lo) (f a).pos w) :
    (f (uniqueCode a i)).neg v := by
  rw [numeral 20] at e
  exact (f _).reject.abstracted (collision lo read ne g fresh low) e yes

#print axioms collision
#print axioms rejectOnly
end LTF.TOP3.Command.Heredity.Unique
