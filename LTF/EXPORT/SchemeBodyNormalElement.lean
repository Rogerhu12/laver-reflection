import LTF.EXPORT.SchemeBodyNormalSatisfaction
import LTF.B.FromTape.WitnessNormalElementIndex

/-! Read the actual independent builder through shared exact syntax.
Bound-name comparisons are supplied by the common constructor lemmas. -/
namespace LTF.EXPORT.SchemeCode.Normal.Indexed
open LaverReflection (T N inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula

abbrev element := LTF.B.FromTape.Body.Normal.Indexed.element

theorem elementRead {e v w : T} (E : Name e) (V : Name v) (W : Name w)
    (i : T) (I : Name i) :
    (kit.elem E V W i I).val = element E.val V.val W.val I.val := by
  let i₁ := inc i
  let i₂ := inc i₁
  let i₃ := inc i₂
  let i₄ := inc i₃
  let i₅ := inc i₄
  let i₆ := inc i₅
  let i₇ := inc i₆
  let I₁ := next I
  let I₂ := next I₁
  let I₃ := next I₂
  let I₄ := next I₃
  let I₅ := next I₄
  let I₆ := next I₅
  let I₇ := next I₆
  change conj (kit.map E V W i I).val
    (all I.val (imp (kit.natural I i₁ I₁).val
      (ex I₁.val (ex I₂.val (ex I₃.val
        (conj (kit.lang I I₁ i₄ I₄).val
          (conj (kit.satLang I V I₁ I₂ i₄ I₄).val
            (conj (kit.satLang I W I₁ I₃ i₄ I₄).val
              (all I₄.val (imp (kit.map I₄ I V i₅ I₅).val
                (ex I₅.val (conj (kit.map I₅ I W i₆ I₆).val
                  (conj (kit.transPort E I I₄ I₅ i₆ I₆).val
                    (all I₆.val (imp (mem I₆.val I₁.val)
                      (iff (kit.entry I₂ I₆ I₄ i₇ I₇).val
                        (kit.entry I₃ I₆ I₅ i₇ I₇).val)))))))))))))))) = _
  simp only [mappingRead,naturalRead,languageRead,satisfactionRead,transportRead,entryRead]
  rfl

#print axioms elementRead
end LTF.EXPORT.SchemeCode.Normal.Indexed
