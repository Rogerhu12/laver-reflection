import LTF.EXPORT.TranslationTerms

/-! Keep the fixed graph templates opaque while defining the writer's
internal tape predicate. The induction variable and every tape address
range over the PA model. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model
open LTF.B.FromTape.Translate
variable {M : Type} [Ops M]

private theorem readDef : Definable₄ (Sequence.Read (M := M)) := by
  unfold Definable₄ Sequence.Read S
  definable

private theorem ruleDef :
    Definable₄ (fun B c i r : M => Rule (Sequence.Seen B c i) r) := by
  unfold Definable₄ Rule Step ValRow MatRow BlockRow
  unfold Sequence.Seen LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply app₄ readDef
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex
    | apply Polynomial.zeroValue
    | apply Polynomial.nextValue
    | apply Polynomial.addValue
    | apply Polynomial.mulValue
    | apply Polynomial.powValue
    | apply Polynomial.eqMatrix
    | apply Polynomial.ltMatrix
    | apply Polynomial.univ
    | apply Polynomial.exist
    | apply Polynomial.binder
    | apply Polynomial.equal
    | apply Polynomial.member
    | apply Polynomial.conj
    | apply Polynomial.imp
    | apply Polynomial.neg
    | apply Polynomial.all
    | apply Polynomial.node
    | apply Polynomial.successor
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dt_add
    | apply dt_pow

theorem writtenDef : Definable (Written (M := M)) := by
  unfold Definable Written Sequence.Prov Sequence.Good
  repeat' first
    | apply app₄ ruleDef
    | apply app₄ readDef
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex
    | apply Polynomial.successor
    | apply dt_var
    | apply dt_const
    | apply dt_pow

#print axioms writtenDef
end LTF.EXPORT.Translation
