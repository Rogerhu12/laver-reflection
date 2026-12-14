import LTF.SUPPLY.OutputInvert
import LTF.SUPPLY.TranslateFinite

/-! Separation of the leaves in one matrix instruction.
The depth and every work name belong to the arbitrary PA model. -/
namespace LTF.SUPPLY.MatrixLiteral
open LTF.A.Model
open LTF.I.Translate LTF.I.Translate.PAInd LTF.I.Translate.Internal
open LTF.SUPPLY.TranslateFinite (Literal)

variable {M : Type} [Ops M] [IsPA M]
variable {c d j z p tip i r : M}

theorem termAtomDifferent (k : Nat) (small : k = 0 ∨ k = 1)
    (proof : Derived program (termRow c d j z p)) (lit : Literal p tip) :
    tip ≠ bin k (high d) (high (S d)) := by
  have two : k ≠ 2 := by rcases small with rfl | rfl <;> decide
  have four : k ≠ 4 := by rcases small with rfl | rfl <;> decide
  intro same
  rcases lit with ⟨direct,_⟩ | ⟨_,x,y,universal⟩
  · have target : p = bin k (high d) (high (S d)) := direct.trans same
    cases Output.invertTerm proof with
    | var a l depth out =>
      have eq := out.symm.trans target
      have labels := (pair_inj (pair_inj eq).2).1
      have ld : l = d := Output.highInj labels
      have strict : lt l d := by
        rw [depth,add_succ]
        exact lt_of_le_of_lt (le_add_right l a) (lt_succ_self (add l a))
      rw [ld] at strict
      exact lt_irrefl _ strict
    | zero out =>
      exact Output.tagClash two (target.symm.trans out)
    | succ a q child out =>
      exact Output.tagClash two (target.symm.trans out)
    | op o a b q s left right out =>
      exact Output.tagClash two (target.symm.trans out)
  · exact Output.tagClash four (same.symm.trans universal)

theorem termBinderDifferent
    (proof : Derived program (termRow c d j z p)) (lit : Literal p tip)
    (different : high j ≠ high i) :
    tip ≠ bin 4 (high i) r := by
  intro same
  rcases lit with ⟨_,x,y,atom | atom⟩ | ⟨negative,_,_,_⟩
  · exact Output.tagClash (i := 0) (j := 4) (by decide) (atom.symm.trans same)
  · exact Output.tagClash (i := 1) (j := 4) (by decide) (atom.symm.trans same)
  · have target : p = unary 2 (bin 4 (high i) r) :=
      negative.trans (congrArg (unary 2) same)
    cases Output.invertTerm proof with
    | var a l depth out =>
      exact Output.tagClash (i := 0) (j := 2) (by decide) (out.symm.trans target)
    | zero out =>
      have eq := (Output.binInj (Output.unaryInj (out.symm.trans target))).1
      exact Output.high_ne_zero i eq.symm
    | succ a q child out =>
      exact different (Output.binInj (Output.unaryInj (out.symm.trans target))).1
    | op o a b q s left right out =>
      exact different (Output.binInj (Output.unaryInj (out.symm.trans target))).1

theorem workDifferent (d : M) : high (S (S d)) ≠ high d := by
  intro eq
  have code := Output.highInj eq
  have strict := lt_trans (lt_succ_self d) (lt_succ_self (S d))
  rw [code] at strict
  exact lt_irrefl _ strict

#print axioms termAtomDifferent
#print axioms termBinderDifferent
end LTF.SUPPLY.MatrixLiteral
