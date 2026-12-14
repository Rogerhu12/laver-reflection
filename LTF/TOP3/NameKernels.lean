import LTF.TOP3.NameRecursive
import LTF.TOP3.NameBinary

/-! The three concrete arithmetic recursions in the original
translation. Their nested work variables retain the actual Fin
indices of the template at each recursive invocation. -/
namespace LTF.TOP3.Command.Names.Recursion
open LTF.A.Model LTF.LA2.Checker
open LTF.H6.Names (mem ord)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {s t h H l d v i k x y j n r u z a b c q o : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {F : M → M}
variable {w y' : World L p d} {m : Nat} {D : Test (frame L p d)}
open LTF.B.ArithGraph (Binary Ternary Scoped u₂ u₃ u₄ fresh)
variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem addRecipe (x : M) :
    Recipe L p v hd B.ArithGraph.eq (fun _ a b => B.ArithGraph.successor a b) x (add x) := by
  constructor
  · unfold Definable₂ beta ord
    exact dp_eq (dt_var 1)
      (dt_pair (dt_const _) (dt_add (dt_const x) (dt_var 0)))
  · exact fun a b => a.add b
  · intro m w y i j a b hc
    rw [eqLabel] at hc ⊢
    rw [add_zero]
    exact (outEq g hd hc a b).change eq_comm
  intro m w z y i j k _ a b hc
  rw [add_succ]
  exact successorAt g hd f j.val k.val a b hc

variable (p₁ : lt (num 1) h)
include p₁

theorem plus (i j q : Fin m)
    (xs : Load w (num i.val) (beta x)) (ys : Load w (num j.val) (beta k))
    (zs : Load w (num q.val) z) (hc : lt (label (B.ArithGraph.addition i j q)) d) :
    Out (signs L p v hd) (label (B.ArithGraph.addition i j q)) w (z = beta (add x k)) :=
  recursionAnswer g hd f (addRecipe g hd f x) p₁ i j q xs ys zs hc

theorem mulRecipe (x : M) :
    Recipe L p v hd (fun _ a => B.ArithGraph.numeral 0 a)
      (fun w a b => B.ArithGraph.addition a w b) x (mul x) := by
  constructor
  · unfold Definable₂ beta ord
    exact dp_eq (dt_var 1)
      (dt_pair (dt_const _) (dt_mul (dt_const x) (dt_var 0)))
  · exact fun a b => a.mul b
  · intro m w y i j _ b hc
    rw [mul_zero]
    exact emptyAt g hd f j.val b hc
  intro m w z y i j k a b c hc
  rw [mul_succ]
  exact plus g hd f p₁ j i k b a c hc

theorem times (i j q : Fin m)
    (xs : Load w (num i.val) (beta x)) (ys : Load w (num j.val) (beta k))
    (zs : Load w (num q.val) z) (hc : lt (label (B.ArithGraph.multiplication i j q)) d) :
    Out (signs L p v hd) (label (B.ArithGraph.multiplication i j q)) w (z = beta (mul x k)) :=
  recursionAnswer g hd f (mulRecipe g hd f p₁ x) p₁ i j q xs ys zs hc

theorem powRecipe (x : M) :
    Recipe L p v hd (fun _ a => B.ArithGraph.numeral 1 a)
      (fun w a b => B.ArithGraph.multiplication a w b) x (pow x) := by
  constructor
  · unfold Definable₂ beta ord
    exact dp_eq (dt_var 1)
      (dt_pair (dt_const _) (dt_pow (dt_const x) (dt_var 0)))
  · exact fun a b => a.pow b
  · intro m w y i j _ b hc
    rw [pow_zero]
    exact oneAt g hd f j.val b hc
  intro m w z y i j k a b c hc
  rw [pow_succ]
  exact times g hd f p₁ j i k b a c hc

theorem power (i j q : Fin m)
    (xs : Load w (num i.val) (beta x)) (ys : Load w (num j.val) (beta k))
    (zs : Load w (num q.val) z) (hc : lt (label (B.ArithGraph.exponentiation i j q)) d) :
    Out (signs L p v hd) (label (B.ArithGraph.exponentiation i j q)) w (z = beta (pow x k)) :=
  recursionAnswer g hd f (powRecipe g hd f p₁ x) p₁ i j q xs ys zs hc

end LTF.TOP3.Command.Names.Recursion

namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}
variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem kernels (p₁ : lt (num 1) h) : Kernels L p v hd := by
  constructor
  · intro w i j x a b c hc
    exact Recursion.plus g hd f p₁ (m := 3) 0 1 2 a b c hc
  · intro w i j x a b c hc
    exact Recursion.times g hd f p₁ (m := 3) 0 1 2 a b c hc
  intro w i j x a b c hc
  exact Recursion.power g hd f p₁ (m := 3) 0 1 2 a b c hc

#print axioms kernels
end LTF.TOP3.Command.Names
