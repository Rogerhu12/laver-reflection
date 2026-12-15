import LTF.B.FromTape.WitnessNormalClauseIndex

/-! The satisfaction test is compared at its five actual clauses.
Small read lemmas stop at map, entry, tag, and agreement builders. -/
namespace LTF.B.FromTape.Body.Normal.Indexed
open LaverReflection (T N inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index (indices atBinder)

def satisfactionRows (a v l r n : Nat) :=
  all n (imp (mem n r)
    (ex (n+1) (conj (mem (n+1) l)
      (ex (n+2) (conj (mapping (n+2) a v (n+3))
        (ordered n (n+1) (n+2) (n+3)))))))

def satisfactionNegation (l r s n : Nat) :=
  all n (all (n+1)
    (imp (conj (mem n l) (unary 2 (n+1) n (n+2)))
      (iff (entry r (n+1) s (n+2)) (neg (entry r n s (n+2))))))

def satisfactionImplication (l r s n : Nat) :=
  all n (all (n+1) (all (n+2)
    (imp (conj (mem n l) (conj (mem (n+1) l) (binary 3 (n+2) n (n+1) (n+3))))
      (iff (entry r (n+2) s (n+3))
        (imp (entry r n s (n+3)) (entry r (n+1) s (n+3)))))))

def satisfactionUniversal (a v l r s n : Nat) :=
  all n (all (n+1) (all (n+2)
    (imp (conj (mem n a) (conj (mem (n+1) l) (binary 4 (n+2) n (n+1) (n+3))))
      (iff (entry r (n+2) s (n+3))
        (all (n+3) (imp
          (conj (mapping (n+3) a v (n+4)) (agree n s (n+3) (n+4)))
          (entry r (n+1) (n+3) (n+4))))))))

def satisfactionBody (a v l r s n : Nat) :=
  conj (equalityClause a r s n) (conj (membershipClause a r s n)
    (conj (satisfactionNegation l r s n)
      (conj (satisfactionImplication l r s n) (satisfactionUniversal a v l r s n))))

def satisfaction (a v l r n : Nat) :=
  conj (satisfactionRows a v l r n)
    (all n (imp (mapping n a v (n+1)) (satisfactionBody a v l r n (n+1))))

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

theorem satisfactionRowsIndices {σ τ : Nat → Nat} {a v l r a' v' l' r' n m : Nat}
    (ha : a < n) (hv : v < n) (hl : l < n) (hr : r < n)
    (ha' : a' < m) (hv' : v' < m) (hl' : l' < m) (hr' : r' < m)
    (sameA : σ a = τ a') (sameV : σ v = τ v')
    (sameL : σ l = τ l') (sameR : σ r = τ r') :
    indices σ (satisfactionRows a v l r n) =
      indices τ (satisfactionRows a' v' l' r' m) := by
  unfold satisfactionRows
  apply allIndices
  apply impIndices
  · exact memIndices (freshAt n m σ τ 1 0 (by decide)) (oldAt hr hr' sameR 1)
  · apply exIndices
    apply conjIndices
    · exact memIndices (freshAt n m σ τ 2 1 (by decide)) (oldAt hl hl' sameL 2)
    · apply exIndices
      apply conjIndices
      · exact mappingIndices
          (f := n+2) (d := a) (r := v) (f' := m+2) (d' := a') (r' := v')
          (n := n+3) (m := m+3)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (freshAt n m σ τ 3 2 (by decide)) (oldAt ha ha' sameA 3) (oldAt hv hv' sameV 3)
      · exact orderedIndices
          (p := n) (x := n+1) (y := n+2) (p' := m) (x' := m+1) (y' := m+2)
          (n := n+3) (m := m+3)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (freshAt n m σ τ 3 0 (by decide))
          (freshAt n m σ τ 3 1 (by decide))
          (freshAt n m σ τ 3 2 (by decide))

theorem satisfactionNegationIndices {σ τ : Nat → Nat} {l r s l' r' s' n m : Nat}
    (hl : l < n) (hr : r < n) (hs : s < n)
    (hl' : l' < m) (hr' : r' < m) (hs' : s' < m)
    (sameL : σ l = τ l') (sameR : σ r = τ r') (sameS : σ s = τ s') :
    indices σ (satisfactionNegation l r s n) =
      indices τ (satisfactionNegation l' r' s' m) := by
  unfold satisfactionNegation
  apply allIndices
  apply allIndices
  apply impIndices
  · apply conjIndices
    · exact memIndices (freshAt n m σ τ 2 0 (by decide)) (oldAt hl hl' sameL 2)
    · exact unaryIndices 2
        (p := n+1) (a := n) (p' := m+1) (a' := m) (n := n+2) (m := m+2)
        (by omega) (by omega) (by omega) (by omega)
        (freshAt n m σ τ 2 1 (by decide)) (freshAt n m σ τ 2 0 (by decide))
  · apply iffIndices
    · exact entryIndices
        (f := r) (x := n+1) (y := s) (f' := r') (x' := m+1) (y' := s')
        (n := n+2) (m := m+2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (oldAt hr hr' sameR 2) (freshAt n m σ τ 2 1 (by decide)) (oldAt hs hs' sameS 2)
    · apply negIndices
      exact entryIndices
        (f := r) (x := n) (y := s) (f' := r') (x' := m) (y' := s')
        (n := n+2) (m := m+2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (oldAt hr hr' sameR 2) (freshAt n m σ τ 2 0 (by decide)) (oldAt hs hs' sameS 2)

theorem satisfactionImplicationIndices {σ τ : Nat → Nat} {l r s l' r' s' n m : Nat}
    (hl : l < n) (hr : r < n) (hs : s < n)
    (hl' : l' < m) (hr' : r' < m) (hs' : s' < m)
    (sameL : σ l = τ l') (sameR : σ r = τ r') (sameS : σ s = τ s') :
    indices σ (satisfactionImplication l r s n) =
      indices τ (satisfactionImplication l' r' s' m) := by
  unfold satisfactionImplication
  apply allIndices
  apply allIndices
  apply allIndices
  apply impIndices
  · apply conjIndices
    · exact memIndices (freshAt n m σ τ 3 0 (by decide)) (oldAt hl hl' sameL 3)
    · apply conjIndices
      · exact memIndices (freshAt n m σ τ 3 1 (by decide)) (oldAt hl hl' sameL 3)
      · exact binaryIndices 3
          (p := n+2) (a := n) (b := n+1) (p' := m+2) (a' := m) (b' := m+1)
          (n := n+3) (m := m+3)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (freshAt n m σ τ 3 2 (by decide))
          (freshAt n m σ τ 3 0 (by decide))
          (freshAt n m σ τ 3 1 (by decide))
  · apply iffIndices
    · exact entryIndices
        (f := r) (x := n+2) (y := s) (f' := r') (x' := m+2) (y' := s')
        (n := n+3) (m := m+3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (oldAt hr hr' sameR 3) (freshAt n m σ τ 3 2 (by decide)) (oldAt hs hs' sameS 3)
    · apply impIndices
      · exact entryIndices
          (f := r) (x := n) (y := s) (f' := r') (x' := m) (y' := s')
          (n := n+3) (m := m+3)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (oldAt hr hr' sameR 3) (freshAt n m σ τ 3 0 (by decide)) (oldAt hs hs' sameS 3)
      · exact entryIndices
          (f := r) (x := n+1) (y := s) (f' := r') (x' := m+1) (y' := s')
          (n := n+3) (m := m+3)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (oldAt hr hr' sameR 3) (freshAt n m σ τ 3 1 (by decide)) (oldAt hs hs' sameS 3)

theorem satisfactionUniversalIndices {σ τ : Nat → Nat} {a v l r s a' v' l' r' s' n m : Nat}
    (ha : a < n) (hv : v < n) (hl : l < n) (hr : r < n) (hs : s < n)
    (ha' : a' < m) (hv' : v' < m) (hl' : l' < m) (hr' : r' < m) (hs' : s' < m)
    (sameA : σ a = τ a') (sameV : σ v = τ v') (sameL : σ l = τ l')
    (sameR : σ r = τ r') (sameS : σ s = τ s') :
    indices σ (satisfactionUniversal a v l r s n) =
      indices τ (satisfactionUniversal a' v' l' r' s' m) := by
  unfold satisfactionUniversal
  apply allIndices
  apply allIndices
  apply allIndices
  apply impIndices
  · apply conjIndices
    · exact memIndices (freshAt n m σ τ 3 0 (by decide)) (oldAt ha ha' sameA 3)
    · apply conjIndices
      · exact memIndices (freshAt n m σ τ 3 1 (by decide)) (oldAt hl hl' sameL 3)
      · exact binaryIndices 4
          (p := n+2) (a := n) (b := n+1) (p' := m+2) (a' := m) (b' := m+1)
          (n := n+3) (m := m+3)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (freshAt n m σ τ 3 2 (by decide))
          (freshAt n m σ τ 3 0 (by decide))
          (freshAt n m σ τ 3 1 (by decide))
  · apply iffIndices
    · exact entryIndices
        (f := r) (x := n+2) (y := s) (f' := r') (x' := m+2) (y' := s')
        (n := n+3) (m := m+3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (oldAt hr hr' sameR 3) (freshAt n m σ τ 3 2 (by decide)) (oldAt hs hs' sameS 3)
    · apply allIndices
      apply impIndices
      · apply conjIndices
        · exact mappingIndices
            (f := n+3) (d := a) (r := v) (f' := m+3) (d' := a') (r' := v')
            (n := n+4) (m := m+4)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (freshAt n m σ τ 4 3 (by decide)) (oldAt ha ha' sameA 4) (oldAt hv hv' sameV 4)
        · exact agreeIndices
            (i := n) (s := s) (t := n+3) (i' := m) (s' := s') (t' := m+3)
            (n := n+4) (m := m+4)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (freshAt n m σ τ 4 0 (by decide)) (oldAt hs hs' sameS 4)
            (freshAt n m σ τ 4 3 (by decide))
      · exact entryIndices
          (f := r) (x := n+1) (y := n+3) (f' := r') (x' := m+1) (y' := m+3)
          (n := n+4) (m := m+4)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (oldAt hr hr' sameR 4)
          (freshAt n m σ τ 4 1 (by decide)) (freshAt n m σ τ 4 3 (by decide))

theorem satisfactionBodyIndices {σ τ : Nat → Nat} {a v l r s a' v' l' r' s' n m : Nat}
    (ha : a < n) (hv : v < n) (hl : l < n) (hr : r < n) (hs : s < n)
    (ha' : a' < m) (hv' : v' < m) (hl' : l' < m) (hr' : r' < m) (hs' : s' < m)
    (sameA : σ a = τ a') (sameV : σ v = τ v') (sameL : σ l = τ l')
    (sameR : σ r = τ r') (sameS : σ s = τ s') :
    indices σ (satisfactionBody a v l r s n) =
      indices τ (satisfactionBody a' v' l' r' s' m) :=
  conjIndices (equalityIndices ha hr hs ha' hr' hs' sameA sameR sameS)
    (conjIndices (membershipIndices ha hr hs ha' hr' hs' sameA sameR sameS)
      (conjIndices (satisfactionNegationIndices hl hr hs hl' hr' hs' sameL sameR sameS)
        (conjIndices (satisfactionImplicationIndices hl hr hs hl' hr' hs' sameL sameR sameS)
          (satisfactionUniversalIndices ha hv hl hr hs ha' hv' hl' hr' hs'
            sameA sameV sameL sameR sameS))))

theorem satisfactionIndices {σ τ : Nat → Nat} {a v l r a' v' l' r' n m : Nat}
    (ha : a < n) (hv : v < n) (hl : l < n) (hr : r < n)
    (ha' : a' < m) (hv' : v' < m) (hl' : l' < m) (hr' : r' < m)
    (sameA : σ a = τ a') (sameV : σ v = τ v')
    (sameL : σ l = τ l') (sameR : σ r = τ r') :
    indices σ (satisfaction a v l r n) = indices τ (satisfaction a' v' l' r' m) := by
  unfold satisfaction
  apply conjIndices
  · exact satisfactionRowsIndices ha hv hl hr ha' hv' hl' hr' sameA sameV sameL sameR
  · apply allIndices
    apply impIndices
    · exact mappingIndices
        (f := n) (d := a) (r := v) (f' := m) (d' := a') (r' := v')
        (n := n+1) (m := m+1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (newName n m σ τ) (oldName ha ha' sameA) (oldName hv hv' sameV)
    · exact satisfactionBodyIndices
        (a := a) (v := v) (l := l) (r := r) (s := n)
        (a' := a') (v' := v') (l' := l') (r' := r') (s' := m)
        (n := n+1) (m := m+1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (oldName ha ha' sameA) (oldName hv hv' sameV)
        (oldName hl hl' sameL) (oldName hr hr' sameR) (newName n m σ τ)

#print axioms satisfactionRead
#print axioms satisfactionIndices
end LTF.B.FromTape.Body.Normal.Indexed
