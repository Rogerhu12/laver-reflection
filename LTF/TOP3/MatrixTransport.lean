import LTF.TOP3.MatrixContest

/-! For an internal subformula of the antecedent, the arrow
with the original consequent still fits. Its spare level pays
for a choice at a universal binder. The width doubles at the
next structural layer, covering the choice and the recursive cost. -/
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
  {w z w' z' : StateAt L (slots p d) K j}


open Syntax (tower width widthNext)

private theorem belowArrow (small : lt c a) (l : lt (arrow a u) d) :
    lt (arrow c u) d := by
  have r : le (pair c (pair u (num 0))) (pair a (pair u (num 0))) :=
    mul_le_mul_right (pow_le_pow_two (le_of_lt small)) _
  exact lt_of_le_of_lt
    (mul_le_mul_left (add_le_add_right (mul_le_mul_left r (num 2)) (num 1)) (pow (num 2) (num 3))) l

theorem widthBase (n : M) : le (num 5) (width (S n)) := by
  have t : le (num 3) (width n) := le_mul_of_pos_right _ (two_pow_pos _)
  rw [widthNext]
  refine le_trans ?_ (Wire.plusMono t t)
  rw [← num_add]
  exact le_of_lt (num_lt.mpr (by decide))

private def Layered (L : Series T h H l) (p : Env.Finite P b) (K B v d : M)
    (U : M → M → Prop) (u n : M) :=
  ∀ c t, tower (S n) = t → lt c t → lt (arrow c u) d → WF c →
    Tested L p K B v d U (width (S n)) c

private theorem layeredDef (c : Chain T h H l X) (p : Env.Finite P b)
    (K B v d u : M) (g : Definable₂ U) :
    Definable (Layered c.series p K B v d U u) := by
  unfold Definable Layered width arrow LTF.H.pack S
  simp only [List.foldr]
  repeat' first
    | apply app₂ (R := fun x y : M => tower x = y) Syntax.towerDef
    | apply app₂ (testedDef c p K B v d g)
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
  (g : Lines C.series (edit p d) (atomAt C.series raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include book g hi

private theorem equalCost (l : lt (equal x y) d) :
    ClosesAt I p d B v (num 5) (equal x y) := by
  rintro w z t ⟨time,col,age,k,link,h⟩ step yes no
  exact replaceEq (w := w) (z := z) (t₁ := t) book g hi l link time col age h step yes no

private theorem memberCost (l : lt (LTF.H.pack 1 [x,y]) d) :
    ClosesAt I p d B v (num 5) (LTF.H.pack 1 [x,y]) := by
  rintro w z t ⟨time,col,age,k,link,h⟩ step yes no
  obtain ⟨s,a,_⟩ := Frame.cut step (le_of_lt (num_lt.mpr (by decide : 4 < 5)))
  exact replaceMem (w := w) (z := z) (t₁ := s) book g hi l link time col age h a yes no

theorem layered (a u n : M) (small : lt a (tower (S n))) (low : lt (arrow a u) d)
    (wf : WF a) : ClosesAt I p d B v (width (S n)) a := by
  apply (book.tested g hi (argL low)).mpr
  suffices Layered C.series p K B v d U u n from this _ _ rfl small low wf
  apply induction_on n (layeredDef C p K B v d u book.dp)
  · intro t x e l b f
    rw [← e,Syntax.rise,Syntax.start,pow_zero,numeral 0] at l
    have k := lt_succ.mp l
    have z : lt (num 0) t := by
      cases Run.shape f <;> exact pair_pos ..
    exact (not_lt_of_le k z).elim
  intro m ih c t e l b f
  rw [← e] at l
  have prior (x : M) (k : lt x c) (a : lt x (tower (S m))) (w : WF x) :
      ClosesAt I p d B v (width (S m)) x :=
    (book.tested g hi (lt_trans k (argL b))).mpr (ih _ _ rfl a (belowArrow k b) w)
  have up : le (width (S m)) (width (S (S m))) := by
    rw [widthNext (S m)]
    exact le_add_right ..
  apply (book.tested g hi (argL b)).mp
  cases Run.shape f with
  | eq i j => exact (equalCost (C := C) book g hi (argL b)).later (widthBase _)
  | mem i j => exact (memberCost (C := C) book g hi (argL b)).later (widthBase _)
  | neg x w =>
    have r := prior x (Height.negSmall _) (Syntax.smallerNeg l) w
    exact (r.flip g hi (argL b)).later up
  | imp x y w t =>
    obtain ⟨s,k⟩ := Syntax.smallerArrow l
    have left := prior x (Height.left ..) s w
    have right := prior y (Height.right ..) k t
    exact (left.joined right g hi (argL b)).later up
  | all i x w =>
    have sz := Syntax.smallerAll l
    have prev := prior x (Height.sub ..) sz w
    have child := belowArrow (Height.sub i x) b
    have q := le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) (spanSize (S K))) hi
    have dec := choose C (Env.liftFinite p d) g (book.leaves p d) q
      (argL child) (Rank.spare child)
    apply (prev.bind g hi (book.leaves p d) (argL b) dec).later
    have depthLe := le_trans (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _)))
      (Syntax.size sz)
    rw [widthNext (S m)]
    refine add_le_add_right (le_trans depthLe ?_) _
    rw [widthNext]
    exact le_add_right ..

#print axioms layered
end LTF.TOP3.Command.Age.Matrix