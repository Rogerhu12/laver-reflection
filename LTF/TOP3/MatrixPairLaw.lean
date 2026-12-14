import LTF.TOP3.MatrixChoosePair
import LTF.TOP3.MatrixNonlogical

/-! Pairing on the selected domain uses three steps. Its two
arguments are unrestricted labels from the actual assignment. -/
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
open Heredity
open Names (pairBody pairCode)
variable {rank : M → M} {G : Graded P raw rank s}
  {I : Scale C.series (Expiry.restrictedRows G p) (Expiry.look G p) (S K)}
  {w z : StateAt C.series (slots (Expiry.finite G p) d) K (S (peak d))}
  {r₀ q V₀ : M}

variable (book : Book I U)
  (g : Lines C.series (edit (Expiry.finite G p) d) (atomAt C.series raw U d b)
    K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include book g hi

open LTF.I.References LTF.B.HeadCheck

theorem pairCost (l : lt (pairCode i j r r₀) d)
    (ik : i ≠ r) (jk : j ≠ r) (ir : i ≠ r₀) (jr : j ≠ r₀) (kr : r ≠ r₀) :
    Cost C.series (Expiry.finite G p) K (S (peak d)) d B v (num 3) (pairCode i j r r₀) := by
  intro w z path no
  obtain ⟨w₀,k,tail⟩ := (g.allAt hi w l).mp no
  obtain ⟨z₀,path₀,_⟩ := k.lift path
  obtain ⟨w₁,h,bad⟩ := (g.allAt hi w₀ (subLow l)).mp tail
  obtain ⟨z₁,path₁,_⟩ := h.lift path₀
  obtain ⟨a,left⟩ := readLabel (Expiry.finite G p) w₁ (varLow l)
  obtain ⟨b,right⟩ := readLabel (Expiry.finite G p) w₁ (varLow (subLow l))
  exact choosePair (C := C) book g hi (subLow (subLow l)) ik jk ir jr kr left right path₁ bad

theorem pairPaid (l : lt c d)
    (f : Runs (LTF.B.Raw.ZACode.fixed .pair) (pair u c) (num 1)) :
    RateCost C.series (Expiry.finite G p) K (S (peak d)) d B v (stages d) c := by
  have label : c = pairCode (num 0) (num 1) (num 2) (num 3) :=
    (ZF.literal .pair f).2.trans H6.Literal.pairLabelCode
  rw [label] at l ⊢
  have ne {a b : Nat} (n : a ≠ b) : (num a : M) ≠ num b := fun e => n (num_inj.mp e)
  refine rateWeaken (n := num 3) ⟨l,?_⟩ ?_
  · intro w z path no
    exact pairCost (C := C) book g hi l (ne (by decide)) (ne (by decide))
      (ne (by decide)) (ne (by decide)) (ne (by decide)) w z path no
  exact le_trans (le_of_lt (num_lt.mpr (by decide : 3 < 5)))
    (le_trans (widthBase (S (add (peak d) (peak d)))) (widthFits _))

#print axioms pairCost
#print axioms pairPaid
end LTF.TOP3.Command.Age.Matrix
