import LTF.SUPPLY.OutputInvert

/-! A translated term cannot equal a local arithmetic kernel. The result
is uniform in all internal codes, depths, work names and output names.
The only fixed-syntax observation is the outer universal quantifier of
the zero template. -/
namespace LTF.SUPPLY.Output
open LTF.A.Model
open LTF.I.Translate
open LTF.I.Translate.PAInd
open LTF.I.Translate.Internal

variable {M : Type} [Ops M] [IsPA M]

private theorem allNumeral (i : Nat) (a : B.Fm) :
    (num (B.Fm.all i a).code : M) = bin 4 (num i) (num a.code) := by
  change (num (A.Code.cons 4 (A.Code.cons i (A.Code.cons a.code 0))) : M) = _
  rw [num_pair,num_pair,num_pair]
  rfl

private theorem zeroTemplate_ne_loc (i : Nat) (x p : M) :
    (num (B.nm 0 0).code : M) ≠ loc i x p := by
  have shape : (num (B.nm 0 0).code : M) =
      bin 4 (num 7) (num (B.Fm.neg (.mem 7 0)).code) :=
    allNumeral 7 (.neg (.mem 7 0))
  intro h
  exact bin_ne_unary (i := 4) (j := 2) (by decide) _ _ _ (shape.symm.trans h)

theorem empty_ne_kernel (z x y k : M) :
    emptyAt z ≠ loc 0 x (loc 1 y k) :=
  fun h => zeroTemplate_ne_loc 1 y k (locInj h).2

/-- Both the successor kernel and every binary arithmetic kernel begin
with these two fixed local binders. A child output has a different shape,
even when its source, depth and work name are arbitrary internal values. -/
theorem term_ne_kernel {t d j z p : M}
    (h : Derived program (termRow t d j z p)) (x y k : M) :
    p ≠ loc 0 x (loc 1 y k) := by
  cases invertTerm h with
  | var i l depth out =>
      rw [out]
      exact bin_ne_unary (i := 0) (j := 2) (by decide) _ _ _
  | zero out =>
      rw [out]
      exact empty_ne_kernel z x y k
  | succ a q child out =>
      rw [out]
      exact fun e => high_ne_zero j (someInj e).1
  | op o a b q r left right out =>
      rw [out]
      exact fun e => high_ne_zero j (someInj e).1

#print axioms empty_ne_kernel
#print axioms term_ne_kernel
end LTF.SUPPLY.Output
