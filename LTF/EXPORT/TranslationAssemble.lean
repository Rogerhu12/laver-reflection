import LTF.EXPORT.TranslationMatrixWriter
import LTF.EXPORT.TranslationSharedPack
import LTF.EXPORT.TranslationFixedNames
import LTF.EXPORT.TranslationNatural
import LTF.EXPORT.Outputs

/-! Assemble the internal writer at the exact fixed-period consumer.
The numeral naturality is proved internally. Only the finite body
implication remains to be supplied by its independent proof module. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model LTF.B.Recode
open LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
variable {M : Type} [Ops M] [IsPA M]

def FixedBodyBridge : Prop :=
  Under (num FixedNames.natural.code : M) (num FixedNames.shifted.code)
    (Shared.bodyCode (num Shared.parameter))

def NaturalNumerals : Prop :=
  ∀ k p q : M, NumeralPair k p q →
    Implies (localize (num 0) (num Shared.parameter) p) (num FixedNames.natural.code)

theorem naturalNumerals : NaturalNumerals (M := M) := by
  intro k p q pair
  simpa only [FixedNames.natural,Shared.parameter] using numeralNatural pair

private theorem sigmaRoom :
    MatrixRoom Shared.parameter A.sigmaBlock.arity A.sigmaBlock.body := by decide

private theorem parameterDifferent : (num 0 : M) ≠ num Shared.parameter := by
  intro e
  have bad : (0 : Nat) = Shared.parameter := num_inj.mp e
  exact (by decide : (0 : Nat) ≠ Shared.parameter) bad

/-- The numeral and the source instance keep their original internal
indices. The proof code is produced only after translating that same u. -/
theorem fixedTranslation (bridge : FixedBodyBridge (M := M)) : FixedTranslation (M := M) := by
  intro k u a b hi ticket
  obtain ⟨p,q,pair⟩ := numerals k
  have input := commonNumeral pair Shared.parameter (by decide)
  obtain ⟨v,written,comp⟩ := instanceComparison input A.sigmaBlock (by decide) sigmaRoom hi
  obtain ⟨np,_,_,_⟩ := numeralUnique pair
  let ρ : Fin 3 → M := ext b (ext a (ext k Fin.elim0))
  have link : Implies a p :=
    (SchemeNumeralsBack.numeralLink ρ (.var 2) (.var 1) (.var 0) ticket pair).1
  have first : Implies
      (packCode (num 0) a (num FixedNames.source.code))
      (exAnd (num 0) p (num FixedNames.source.code)) :=
    SchemeNumeralsBack.packBack (num 0) link
      (Implies.refl (literalFormed FixedNames.source))
      (np.2.1.arrow FixedNames.sourceSelf.not)
  have second : Implies
      (exAnd (num 0) p (num FixedNames.source.code))
      (exAnd (num Shared.parameter)
        (localize (num 0) (num Shared.parameter) p) (num FixedNames.shifted.code)) :=
    sharedPack (num 0) (num Shared.parameter) parameterDifferent np
      (literalFormed FixedNames.source) (literalFormed FixedNames.shifted)
      FixedNames.sourceSelf FixedNames.shiftedSelf FixedNames.sourceAbsent
      FixedNames.shiftedAbsent FixedNames.replacement
  have readBody : Under (localize (num 0) (num Shared.parameter) p)
      (num FixedNames.shifted.code) (Shared.bodyCode (num Shared.parameter)) :=
    Under.frame (naturalNumerals k p q pair) bridge
  have finalBody : Under (localize (num 0) (num Shared.parameter) p)
      (num FixedNames.shifted.code) v :=
    readBody.trans comp.both.1
  have last : Implies
      (exAnd (num Shared.parameter)
        (localize (num 0) (num Shared.parameter) p) (num FixedNames.shifted.code)) v :=
    Implies.exAndElim (num Shared.parameter) finalBody.toConj comp.targetAbsent
  have move := first.trans (second.trans last)
  refine ⟨v,move.2.2,?_⟩
  intro e
  exact (written_iff (outputEnv k u e v)).mp written

#print axioms fixedTranslation
end LTF.EXPORT.Translation
