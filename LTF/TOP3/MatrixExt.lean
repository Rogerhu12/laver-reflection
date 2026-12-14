import LTF.TOP3.MatrixExtensional
import LTF.TOP3.MatrixNonlogical
import LTF.H6.FreeExt

/-! Extensionality for the literal returned by the original
fixed ZF program, at the existing price of an initial row. -/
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
  {Y : M → M → Prop} {r : M}


open LTF.TOP3.Command.Syntax (peak)
open Relative (Scale Look spanSize spanLe Trace)
open Env (At)
open Heredity (Rows)
variable {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}
  {w z w' z' : StateAt L (slots p d) K (S (peak d))} {q : M}


open Relative (Relation Seen through)
variable {C₀ D₀ : M → M}

variable (book : Book J U)
  (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include book g hi


open LTF.I.References LTF.B.HeadCheck

theorem extAt (l : lt (num LTF.B.ZAx.ext.form.code) d) :
    Cost L p K (S (peak d)) d B v (num 4) (num LTF.B.ZAx.ext.form.code) := by
  have label : (num LTF.B.ZAx.ext.form.code : M) =
      extFormula (num 0) (num 1) (num 2) := LTF.H6.Free.extLabel
  rw [label] at l ⊢
  have distinct {a b : Nat} (neq : a ≠ b) : (num a : M) ≠ num b :=
    fun h => neq (num_inj.mp h)
  exact extCost book g hi l (distinct (by decide)) (distinct (by decide)) (distinct (by decide))

theorem extPaid (l : lt c d)
    (f : Runs (LTF.B.Raw.ZACode.fixed .ext) (pair u c) (num 1)) :
    RateCost L p K (S (peak d)) d B v (stages d) c := by
  rw [(ZF.literal .ext f).2] at l ⊢
  apply rateWeaken (show RateCost L p K (S (peak d)) d B v (num 4) _ from
    ⟨l,extAt book g hi l⟩)
  exact le_trans (le_of_lt (num_lt.mpr (by decide : 4 < 5)))
    (le_trans (widthBase (S (add (peak d) (peak d)))) (widthFits _))

#print axioms extAt
#print axioms extPaid
end LTF.TOP3.Command.Age.Matrix
