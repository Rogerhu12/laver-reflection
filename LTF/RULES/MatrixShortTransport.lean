import LTF.RULES.MatrixShortCloses
import LTF.TOP3.MatrixTransport

/-! Replacement transport on the peak carrier.  Every recursive
antecedent keeps the checked enclosing arrow bound.  This supplies
the spare rank used at a binder without giving a rank bound to an
arbitrary unchecked row.  Atomic costs and the original interval
arithmetic are unchanged. -/
namespace LTF.RULES.MatrixShortTransport
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
open Env (slots edit)
open Relative (Scale Look spanSize)
open Heredity (Rows)
open Syntax (peak tower width widthNext)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l a b x y n K B v d X c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : M → M → M → Prop} {U : M → M → Prop}
  {p : Env.Finite P b} {C : Chain T h H l X}
  {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}

private theorem belowArrow (small : lt c a) (low : lt (arrow a u) d) :
    lt (arrow c u) d := by
  have order : le (pair c (pair u (num 0))) (pair a (pair u (num 0))) :=
    mul_le_mul_right (pow_le_pow_two (le_of_lt small)) _
  exact lt_of_le_of_lt
    (mul_le_mul_left (add_le_add_right (mul_le_mul_left order (num 2)) (num 1))
      (pow (num 2) (num 3))) low

private def Layered (L : Series T h H l) (p : Env.Finite P b) (K B v d : M)
    (U : M → M → Prop) (u n : M) :=
  ∀ c t, tower (S n) = t → lt c t → lt (arrow c u) d →
    MatrixCheckedRank.CodeBound (peak d) (arrow c u) → WF c →
    MatrixShortCloses.Tested L p K B v d U (width (S n)) c

private theorem layeredDef (c : Chain T h H l X) (p : Env.Finite P b)
    (K B v d u : M) (g : Definable₂ U) :
    Definable (Layered c.series p K B v d U u) := by
  unfold Definable Layered MatrixCheckedRank.CodeBound width arrow LTF.H.pack S
  simp only [List.foldr]
  repeat' first
    | apply app₂ (R := fun x y : M => tower x = y) Syntax.towerDef
    | apply app₂ (MatrixShortCloses.testedDef c p K B v d g)
    | apply LTF.TOP3.Run.dpWf
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_pair
    | apply dt_pow
    | apply dt_mul
    | apply dt_add
    | apply dt_var
    | apply dt_const

variable {I : Scale C.series E A (S K)}
  (book : Book I U)
  (g : Lines C.series (edit p d) (atomAt C.series raw U d b)
    K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include book g hi

private theorem equalCost (low : lt (equal x y) d) :
    MatrixShortCloses.ClosesAt I p d B v (num 5) (equal x y) := by
  rintro w z t ⟨time,col,age,k,link,same⟩ step yes no
  exact replaceEq (w := w) (z := z) (t₁ := t) book g hi low
    link time col age same step yes no

private theorem memberCost (low : lt (LTF.H.pack 1 [x,y]) d) :
    MatrixShortCloses.ClosesAt I p d B v (num 5) (LTF.H.pack 1 [x,y]) := by
  rintro w z t ⟨time,col,age,k,link,same⟩ step yes no
  obtain ⟨s,first,_⟩ := Frame.cut step (le_of_lt (num_lt.mpr (by decide : 4 < 5)))
  exact replaceMem (w := w) (z := z) (t₁ := s) book g hi low
    link time col age same first yes no

theorem layered (two : le (num 2) (peak d)) (a u n : M)
    (small : lt a (tower (S n))) (low : lt (arrow a u) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (arrow a u)) (wf : WF a) :
    MatrixShortCloses.ClosesAt I p d B v (width (S n)) a := by
  apply (MatrixShortCloses.tested book g hi two (argL low) (argL bound)).mpr
  suffices Layered C.series p K B v d U u n from this _ _ rfl small low bound wf
  apply induction_on n (layeredDef C p K B v d u book.dp)
  · intro t x eq small low bound wf
    rw [← eq,Syntax.rise,Syntax.start,pow_zero,numeral 0] at small
    have zero := lt_succ.mp small
    have positive : lt (num 0) t := by
      cases Run.shape wf <;> exact pair_pos ..
    exact (not_lt_of_le zero positive).elim
  intro m ih c t eq small low bound wf
  rw [← eq] at small
  have prior (x : M) (less : lt x c) (size : lt x (tower (S m))) (wf : WF x) :
      MatrixShortCloses.ClosesAt I p d B v (width (S m)) x :=
    (MatrixShortCloses.tested book g hi two (lt_trans less (argL low))
      (lt_trans less (argL bound))).mpr
      (ih _ _ rfl size (belowArrow less low) (belowArrow less bound) wf)
  have up : le (width (S m)) (width (S (S m))) := by
    rw [widthNext (S m)]
    exact le_add_right ..
  apply (MatrixShortCloses.tested book g hi two (argL low) (argL bound)).mp
  cases Run.shape wf with
  | eq i j =>
    exact (equalCost (C := C) book g hi (argL low)).later (widthBase _)
  | mem i j =>
    exact (memberCost (C := C) book g hi (argL low)).later (widthBase _)
  | neg x childFormed =>
    have prev := prior x (Height.negSmall _) (Syntax.smallerNeg small) childFormed
    exact (prev.flip g hi (argL low)).later up
  | imp x y leftFormed rightFormed =>
    obtain ⟨first,last⟩ := Syntax.smallerArrow small
    have left := prior x (Height.left ..) first leftFormed
    have right := prior y (Height.right ..) last rightFormed
    exact (left.joined right g hi two (argL low) (argL bound)).later up
  | all i x childFormed =>
    have size := Syntax.smallerAll small
    have prev := prior x (Height.sub ..) size childFormed
    have child := belowArrow (Height.sub i x) low
    have childBound := belowArrow (Height.sub i x) bound
    have q : le (add (spanSize (S K)) (peak d)) H :=
      le_trans (add_le_add_left
        (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) (spanSize (S K))) hi
    have dec := choose C (Env.liftFinite p d) g (book.leaves p d) q
      (argL child) (MatrixCheckedRank.spare two childBound)
    apply (prev.bind g hi two (book.leaves p d) (argL low) (argL bound) dec).later
    have depthLe := le_trans (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _)))
      (Syntax.size size)
    rw [widthNext (S m)]
    refine add_le_add_right (le_trans depthLe ?_) _
    rw [widthNext]
    exact le_add_right ..

#print axioms layered
end LTF.RULES.MatrixShortTransport
