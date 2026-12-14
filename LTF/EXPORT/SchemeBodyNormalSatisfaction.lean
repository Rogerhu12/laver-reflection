import LTF.EXPORT.SchemeBodyNormalClause
import LTF.B.FromTape.WitnessNormalSatisfactionIndex

/-! Read the actual independent builder through shared exact syntax.
Bound-name comparisons are supplied by the common constructor lemmas. -/
namespace LTF.EXPORT.SchemeCode.Normal.Indexed
open LaverReflection (T N inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula

abbrev satisfactionRows := LTF.B.FromTape.Body.Normal.Indexed.satisfactionRows
abbrev satisfactionNegation := LTF.B.FromTape.Body.Normal.Indexed.satisfactionNegation
abbrev satisfactionImplication := LTF.B.FromTape.Body.Normal.Indexed.satisfactionImplication
abbrev satisfactionUniversal := LTF.B.FromTape.Body.Normal.Indexed.satisfactionUniversal
abbrev satisfactionBody := LTF.B.FromTape.Body.Normal.Indexed.satisfactionBody
abbrev satisfaction := LTF.B.FromTape.Body.Normal.Indexed.satisfaction

private def rowsReading {a v l r : T}
    (A : Name a) (V : Name v) (L : Name l) (R : Name r)
    (i : T) (I : Name i) : Formula :=
  let i₁ := inc i
  let i₂ := inc i₁
  let i₃ := inc i₂
  let I₁ := next I
  let I₂ := next I₁
  let I₃ := next I₂
  all I.val (imp (mem I.val R.val)
    (ex I₁.val (conj (mem I₁.val L.val)
      (ex I₂.val (conj (kit.map I₂ A V i₃ I₃).val (kit.op I I₁ I₂ i₃ I₃).val)))))

private theorem rowsRead {a v l r : T}
    (A : Name a) (V : Name v) (L : Name l) (R : Name r)
    (i : T) (I : Name i) :
    rowsReading A V L R i I = satisfactionRows A.val V.val L.val R.val I.val := by
  simp only [rowsReading,mappingRead,orderedRead]
  rfl

private def negationReading {l r s : T} (L : Name l) (R : Name r) (S : Name s)
    (i : T) (I : Name i) : Formula :=
  let i₁ := inc i
  let i₂ := inc i₁
  let I₁ := next I
  let I₂ := next I₁
  all I.val (all I₁.val
    (imp (conj (mem I.val L.val) (kit.un 2 I₁ I i₂ I₂).val)
      (iff (kit.entry R I₁ S i₂ I₂).val (neg (kit.entry R I S i₂ I₂).val))))

private theorem negationRead {l r s : T} (L : Name l) (R : Name r) (S : Name s)
    (i : T) (I : Name i) :
    negationReading L R S i I = satisfactionNegation L.val R.val S.val I.val := by
  simp only [negationReading,unaryRead,entryRead]
  rfl

private def implicationReading {l r s : T} (L : Name l) (R : Name r) (S : Name s)
    (i : T) (I : Name i) : Formula :=
  let i₁ := inc i
  let i₂ := inc i₁
  let i₃ := inc i₂
  let I₁ := next I
  let I₂ := next I₁
  let I₃ := next I₂
  all I.val (all I₁.val (all I₂.val
    (imp (conj (mem I.val L.val) (conj (mem I₁.val L.val) (kit.bin 3 I₂ I I₁ i₃ I₃).val))
      (iff (kit.entry R I₂ S i₃ I₃).val
        (imp (kit.entry R I S i₃ I₃).val (kit.entry R I₁ S i₃ I₃).val)))))

private theorem implicationRead {l r s : T} (L : Name l) (R : Name r) (S : Name s)
    (i : T) (I : Name i) :
    implicationReading L R S i I = satisfactionImplication L.val R.val S.val I.val := by
  simp only [implicationReading,binaryRead,entryRead]
  rfl

private def universalReading {a v l r s : T}
    (A : Name a) (V : Name v) (L : Name l) (R : Name r) (S : Name s)
    (i : T) (I : Name i) : Formula :=
  let i₁ := inc i
  let i₂ := inc i₁
  let i₃ := inc i₂
  let i₄ := inc i₃
  let I₁ := next I
  let I₂ := next I₁
  let I₃ := next I₂
  let I₄ := next I₃
  all I.val (all I₁.val (all I₂.val
    (imp (conj (mem I.val A.val) (conj (mem I₁.val L.val) (kit.bin 4 I₂ I I₁ i₃ I₃).val))
      (iff (kit.entry R I₂ S i₃ I₃).val
        (all I₃.val (imp
          (conj (kit.map I₃ A V i₄ I₄).val (kit.agree I S I₃ i₄ I₄).val)
          (kit.entry R I₁ I₃ i₄ I₄).val))))))

private theorem universalRead {a v l r s : T}
    (A : Name a) (V : Name v) (L : Name l) (R : Name r) (S : Name s)
    (i : T) (I : Name i) :
    universalReading A V L R S i I =
      satisfactionUniversal A.val V.val L.val R.val S.val I.val := by
  simp only [universalReading,binaryRead,entryRead,mappingRead,agreeRead]
  rfl

theorem satisfactionRead {a v l r : T}
    (A : Name a) (V : Name v) (L : Name l) (R : Name r)
    (i : T) (I : Name i) :
    (kit.satLang A V L R i I).val =
      satisfaction A.val V.val L.val R.val I.val := by
  let i₁ := inc i
  let I₁ := next I
  change conj (rowsReading A V L R i I)
    (all I.val (imp (kit.map I A V i₁ I₁).val
      (conj (kit.atom A R I 0 (rel := LaverReflection.eqZ)
          (fun _ X _ Y => kit.eqn X Y) i₁ I₁).val
        (conj (kit.atom A R I 1 (rel := LaverReflection.memZ)
            (fun _ X _ Y => kit.mem X Y) i₁ I₁).val
          (conj (negationReading L R I i₁ I₁)
            (conj (implicationReading L R I i₁ I₁)
              (universalReading A V L R I i₁ I₁))))))) = _
  rw [rowsRead,mappingRead,equalityRead,membershipRead,
    negationRead,implicationRead,universalRead]
  rfl

#print axioms satisfactionRead
end LTF.EXPORT.SchemeCode.Normal.Indexed
