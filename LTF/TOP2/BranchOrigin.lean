import LTF.TOP2.BranchMatrixExt
import LTF.TOP3.MatrixPrice
import LTF.TOP3.CommandZF

/-!
# The extensionality alternative at a real disputed ZF occurrence

Neither the profile charge nor the host interval is enlarged.
The remaining alternatives still concern this very same matrix.
-/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale Look spanSize spanLe Trace)
open Env (At slots edit)
open Heredity (Rows)
open Syntax (peak)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r i j k x y m u v d B K a c : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {raw : M → M → M → Prop} {E : Rows P raw} {A : Look P raw}
  {J : Scale L E A (S K)} {p : Env.Finite P m} {U : M → M → Prop}
  {w z : StateAt L (slots p d) K (S (peak d))} {b : Dial K}
open LTF.I.References LTF.B.HeadCheck LTF.B.Raw.ZACode
open Syntax (limit)
variable {q o : M}

theorem fourStages (d : M) : le (num 4) (stages d) := by
  let t := add (peak d) (peak d)
  have l : le (num 2 : M) (S (S t)) := by
    rw [numeral 1,numeral 0]
    exact Scale.incLe (Scale.incLe (zero_le _))
  have a : le (num 4 : M) (pow (num 2) (S (S t))) :=
    le_trans (.inr (num_pow 2 2)) (pow_le_pow_two l)
  have h := mul_le_mul_right (le_of_lt (num_lt.mpr (by decide : 1 < 3))) (pow (num 2) (S (S t)))
  rw [one_mul] at h
  exact le_trans (le_trans a h) (widthFits t)

variable {I : Scale L E A (S (limit d))}
  (book : Book I U)
  (g : Lines L (edit p d) (atomAt L raw U d m) (limit d) (ceiling d) B v d)
  (hi : le (add (ceiling d) (S (S (peak d)))) H)

include book g hi in
theorem extOrigin (hit : Wire.Occurs d q (one 7 o))
    (ok : Checked (singleton q (one 7 o)) q)
    (src : Runs (fixed .ext) (pair o q) (num 1)) :
    RateCost L p (limit d) (S (peak d)) d B v (stages d) q := by
  have l := lt_of_lt_of_le (Wire.checkedLow ok) (belowHost hit)
  rw [(ZF.literal .ext src).2] at l ⊢
  exact rateWeaken (extRate book g hi l) (fourStages d)

include book g hi in
theorem disputedZF (none : ¬ (High.Contains d .union ∨ High.Contains d .power))
    (hit : Wire.Occurs d q (one 7 o)) (ok : Checked (singleton q (one 7 o)) q)
    (w z : state L p d) (step : (walk L p d).Step (stages d) w z)
    (no : Shown (Rank.no q) (minus B v q) w) :
    Runs (fixed .empty) (pair o q) (num 1) ∨ Runs (fixed .pair) (pair o q) (num 1) ∨
    Runs (fixed .infinity) (pair o q) (num 1) ∨ Runs (fixed .foundation) (pair o q) (num 1) ∨
    ZF.Variable q o := by
  rcases ZF.narrow none hit ok with a|a
  · exact ((extOrigin book g hi hit ok a).2 w z step no).elim
  exact a

#print axioms extOrigin
#print axioms disputedZF
end LTF.TOP3.Command.Age.Matrix