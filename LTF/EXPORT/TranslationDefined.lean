import LTF.EXPORT.TranslationTerms

/-! Define each branch separately. Term definability is dispatched by
the actual constructor, without comparing a successor template with the
much larger multiplication and exponentiation templates. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model
open LTF.B.FromTape.Translate
variable {M : Type} [Ops M]

private theorem readDef : Definable₄ (Sequence.Read (M := M)) := by
  unfold Definable₄ Sequence.Read S
  definable


macro "translationArithmetic" : tactic =>
  `(tactic|
    (simp only [Sequence.Seen,LTF.H.pack,A.Model.node,S,List.foldr] <;>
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
       | apply dt_pair
       | apply dt_var
       | apply dt_const
       | apply dt_add
       | apply dt_mul
       | apply dt_pow))

macro "translationTemplate " p:term : tactic =>
  `(tactic|
    (simp only [Sequence.Seen,LTF.H.pack,A.Model.node,S,List.foldr] <;>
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
       | apply $p
       | apply dt_pair
       | apply dt_var
       | apply dt_const
       | apply dt_add
       | apply dt_mul
       | apply dt_pow))

private def ValueCheck (B c i r : M) :=
  ∃ d t z f, r = LTF.H.pack 0 [d,t,z,f] ∧ (¬ lt z d) ∧
    ValRow (fun k xs => Sequence.Seen B c i (LTF.H.pack k xs)) d t z f

private def MatrixCheck (B c i r : M) :=
  ∃ d p f, r = LTF.H.pack 1 [d,p,f] ∧
    MatRow (fun k xs => Sequence.Seen B c i (LTF.H.pack k xs)) d p f

private def BlockCheck (B c i r : M) :=
  ∃ d b f, r = LTF.H.pack 2 [d,b,f] ∧
    BlockRow (fun k xs => Sequence.Seen B c i (LTF.H.pack k xs)) d b f

private theorem valueCheckDef : Definable₄ (ValueCheck (M := M)) := by
  unfold Definable₄ ValueCheck
  apply dp_ex
  apply dp_ex
  apply dp_ex
  apply dp_ex
  apply dp_and
  · translationArithmetic
  · apply dp_and
    · exact dp_not (dp_lt (dt_var 1) (dt_var 3))
    · unfold ValRow
      apply dp_or
      · translationTemplate (Polynomial.equal)
      · apply dp_or
        · translationTemplate (Polynomial.zeroValue)
        · apply dp_or
          · translationTemplate (Polynomial.nextValue)
          · apply dp_ex
            apply dp_ex
            apply dp_ex
            apply dp_ex
            apply dp_and
            · translationArithmetic
            · apply dp_and
              · translationArithmetic
              · apply dp_or
                · translationTemplate (Polynomial.addValue)
                · apply dp_or
                  · translationTemplate (Polynomial.mulValue)
                  · translationTemplate (Polynomial.powValue)

private theorem matrixCheckDef : Definable₄ (MatrixCheck (M := M)) := by
  unfold Definable₄ MatrixCheck
  apply dp_ex
  apply dp_ex
  apply dp_ex
  apply dp_and
  · translationArithmetic
  · unfold MatRow
    apply dp_or
    · translationTemplate (Polynomial.neg)
    · apply dp_ex
      apply dp_ex
      apply dp_ex
      apply dp_ex
      apply dp_or
      · apply dp_and
        · translationArithmetic
        · apply dp_and
          · translationArithmetic
          · apply dp_or
            · translationTemplate (Polynomial.eqMatrix)
            · translationTemplate (Polynomial.ltMatrix)
      · apply dp_or
        · apply dp_and
          · translationArithmetic
          · apply dp_and
            · translationArithmetic
            · apply dp_or
              · translationTemplate (Polynomial.imp)
              · translationTemplate (Polynomial.conj)
        · apply dp_and
          · translationArithmetic
          · apply dp_and
            · translationArithmetic
            · apply dp_or
              · translationTemplate (Polynomial.univ)
              · translationTemplate (Polynomial.exist)

private theorem blockCheckDef : Definable₄ (BlockCheck (M := M)) := by
  unfold Definable₄ BlockCheck
  apply dp_ex
  apply dp_ex
  apply dp_ex
  apply dp_and
  · translationArithmetic
  · unfold BlockRow
    apply dp_ex
    apply dp_ex
    apply dp_and
    · translationArithmetic
    · apply dp_or
      · translationArithmetic
      · translationTemplate (Polynomial.binder)

private theorem ruleDef :
    Definable₄ (fun B c i r : M => Rule (Sequence.Seen B c i) r) := by
  exact dp_or valueCheckDef (dp_or matrixCheckDef blockCheckDef)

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
