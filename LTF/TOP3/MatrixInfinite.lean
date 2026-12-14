import LTF.TOP3.MatrixLimit

/-! The original infinity row holds in the dynamic table. Both
conjuncts use the very same installed limit and the same eight steps. -/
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

open Names (beta omega holds Ok basePoint nextPoint succTest closure inductiveSet)
variable {r₀ : M}
open Heredity (Original)
variable {rank : M → M}
variable (o : Original P raw rank) (pos : lt (num 0) h)
  (book : Book J U)
  (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include o pos book g hi


open LTF.I.References LTF.B.HeadCheck

theorem infinityCost (base : lt (num 1) h) (l : lt (inductiveSet i j k r) d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r) :
    Cost L p K (S (peak d)) d B v (num 8) (inductiveSet i j k r) := by
  intro w z path no
  obtain ⟨u,h,a⟩ := install p w (exLow l).1 (o.first.mpr (omegaHere base w.1.front)).1
  obtain ⟨y,step,up⟩ := h.lift path
  apply g.existsFails hi z (book.leaves p d) l (g.advanceNeg hi l path no) up
  have law := (exLow l).2
  refine (g.conjoined hi y law).1.mpr ⟨?_,?_⟩
  · rw [numeral 7] at step
    exact containsFirst o pos book g hi base (conjLow law).1 ij jr a step
  exact containsNext o pos book g hi base (conjLow law).2 ij ik jk jr kr a step

omit o pos book g hi in
theorem eightFit (d : M) : le (num 8) (stages d) := by
  have a := widthBase (add (peak d) (peak d))
  refine le_trans ?_ (widthFits (add (peak d) (peak d)))
  rw [Syntax.widthNext (S (add (peak d) (peak d)))]
  refine le_trans ?_ (Wire.plusMono a a)
  rw [← num_add]
  exact le_of_lt (num_lt.mpr (by decide))

theorem infinityPaid (base : lt (num 1) h) (l : lt c d)
    (f : Runs (LTF.B.Raw.ZACode.fixed .infinity) (pair u c) (num 1)) :
    RateCost L p K (S (peak d)) d B v (stages d) c := by
  have label : c = inductiveSet (num 6) (num 4) (num 5) (num 7) :=
    (ZF.literal .infinity f).2.trans H6.Free.Infinity.label
  rw [label] at l ⊢
  have ne {a b : Nat} (n : a ≠ b) : (num a : M) ≠ num b := fun e => n (num_inj.mp e)
  refine rateWeaken ⟨l,?_⟩ (eightFit d)
  intro w z path no
  exact infinityCost o pos book g hi base l (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide)) w z path no

#print axioms infinityCost
#print axioms infinityPaid
end LTF.TOP3.Command.Age.Matrix
