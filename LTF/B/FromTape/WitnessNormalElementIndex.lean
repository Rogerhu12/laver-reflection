import LTF.B.FromTape.WitnessNormalSatisfactionIndex

/-! Structural comparison of the independent elementary-embedding
builder. Its language, satisfaction, mapping and transport subformulas
are read and compared through their exact constituent lemmas. -/
namespace LTF.B.FromTape.Body.Normal.Indexed
open LaverReflection (T N inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index (indices atBinder)

def element (e v w n : Nat) :=
  conj (mapping e v w n)
    (all n (imp (natural n (n+1))
      (ex (n+1) (ex (n+2) (ex (n+3)
        (conj (language n (n+1) (n+4))
          (conj (satisfaction n v (n+1) (n+2) (n+4))
            (conj (satisfaction n w (n+1) (n+3) (n+4))
              (all (n+4) (imp (mapping (n+4) n v (n+5))
                (ex (n+5) (conj (mapping (n+5) n w (n+6))
                  (conj (transport e n (n+4) (n+5) (n+6))
                    (all (n+6) (imp (mem (n+6) (n+1))
                      (iff (entry (n+2) (n+6) (n+4) (n+7))
                        (entry (n+3) (n+6) (n+5) (n+7))))))))))))))))))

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

theorem elementIndices {σ τ : Nat → Nat} {e v w e' v' w' n m : Nat}
    (he : e < n) (hv : v < n) (hw : w < n)
    (he' : e' < m) (hv' : v' < m) (hw' : w' < m)
    (sameE : σ e = τ e') (sameV : σ v = τ v') (sameW : σ w = τ w') :
    indices σ (element e v w n) = indices τ (element e' v' w' m) := by
  unfold element
  apply conjIndices
  · exact mappingIndices he hv hw he' hv' hw' sameE sameV sameW
  · apply allIndices
    apply impIndices
    · exact naturalIndices (a := n) (b := m) (n := n+1) (m := m+1)
        (by omega) (by omega) (newName n m σ τ)
    · apply exIndices
      apply exIndices
      apply exIndices
      apply conjIndices
      · exact languageIndices
          (a := n) (l := n+1) (a' := m) (l' := m+1) (n := n+4) (m := m+4)
          (by omega) (by omega) (by omega) (by omega)
          (freshAt n m σ τ 4 0 (by decide)) (freshAt n m σ τ 4 1 (by decide))
      · apply conjIndices
        · exact satisfactionIndices
            (a := n) (v := v) (l := n+1) (r := n+2)
            (a' := m) (v' := v') (l' := m+1) (r' := m+2)
            (n := n+4) (m := m+4)
            (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
            (freshAt n m σ τ 4 0 (by decide)) (oldAt hv hv' sameV 4)
            (freshAt n m σ τ 4 1 (by decide)) (freshAt n m σ τ 4 2 (by decide))
        · apply conjIndices
          · exact satisfactionIndices
              (a := n) (v := w) (l := n+1) (r := n+3)
              (a' := m) (v' := w') (l' := m+1) (r' := m+3)
              (n := n+4) (m := m+4)
              (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)
              (freshAt n m σ τ 4 0 (by decide)) (oldAt hw hw' sameW 4)
              (freshAt n m σ τ 4 1 (by decide)) (freshAt n m σ τ 4 3 (by decide))
          · apply allIndices
            apply impIndices
            · exact mappingIndices
                (f := n+4) (d := n) (r := v) (f' := m+4) (d' := m) (r' := v')
                (n := n+5) (m := m+5)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (freshAt n m σ τ 5 4 (by decide))
                (freshAt n m σ τ 5 0 (by decide)) (oldAt hv hv' sameV 5)
            · apply exIndices
              apply conjIndices
              · exact mappingIndices
                  (f := n+5) (d := n) (r := w) (f' := m+5) (d' := m) (r' := w')
                  (n := n+6) (m := m+6)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (freshAt n m σ τ 6 5 (by decide))
                  (freshAt n m σ τ 6 0 (by decide)) (oldAt hw hw' sameW 6)
              · apply conjIndices
                · exact transportIndices
                    (e := e) (a := n) (s := n+4) (t := n+5)
                    (e' := e') (a' := m) (s' := m+4) (t' := m+5)
                    (n := n+6) (m := m+6)
                    (by omega) (by omega) (by omega) (by omega)
                    (by omega) (by omega) (by omega) (by omega)
                    (oldAt he he' sameE 6) (freshAt n m σ τ 6 0 (by decide))
                    (freshAt n m σ τ 6 4 (by decide)) (freshAt n m σ τ 6 5 (by decide))
                · apply allIndices
                  apply impIndices
                  · exact memIndices (freshAt n m σ τ 7 6 (by decide))
                      (freshAt n m σ τ 7 1 (by decide))
                  · apply iffIndices
                    · exact entryIndices
                        (f := n+2) (x := n+6) (y := n+4)
                        (f' := m+2) (x' := m+6) (y' := m+4) (n := n+7) (m := m+7)
                        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                        (freshAt n m σ τ 7 2 (by decide))
                        (freshAt n m σ τ 7 6 (by decide))
                        (freshAt n m σ τ 7 4 (by decide))
                    · exact entryIndices
                        (f := n+3) (x := n+6) (y := n+5)
                        (f' := m+3) (x' := m+6) (y' := m+5) (n := n+7) (m := m+7)
                        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                        (freshAt n m σ τ 7 3 (by decide))
                        (freshAt n m σ τ 7 6 (by decide))
                        (freshAt n m σ τ 7 5 (by decide))

#print axioms elementRead
#print axioms elementIndices
end LTF.B.FromTape.Body.Normal.Indexed
