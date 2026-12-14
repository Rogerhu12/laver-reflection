import LTF.B.FromTape.WitnessNormalLanguageIndex

/-! The environment clauses and the two atomic satisfaction clauses.
The latter compare their primitive relation after the actual five
binders; no relation hypothesis remains in either public instance. -/
namespace LTF.B.FromTape.Body.Normal.Indexed
open LaverReflection (T Z inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index (indices atBinder)

def agree (i s t n : Nat) :=
  all n (all (n+1)
    (imp (conj (neg (eq i n)) (entry s n (n+1) (n+2)))
      (entry t n (n+1) (n+2))))

def transport (e a s t n : Nat) :=
  all n (imp (mem n a)
    (ex (n+1) (ex (n+2)
      (conj (entry s n (n+1) (n+3))
        (conj (entry t n (n+2) (n+3))
          (entry e (n+1) (n+2) (n+3)))))))

def atomClause (k a r s : Nat) (relation : Nat → Nat → Formula) (n : Nat) :=
  all n (all (n+1) (all (n+2)
    (imp (conj (mem n a) (conj (mem (n+1) a)
      (binary k (n+2) n (n+1) (n+3))))
      (iff (entry r (n+2) s (n+3))
        (ex (n+3) (ex (n+4)
          (conj (entry s n (n+3) (n+5))
            (conj (entry s (n+1) (n+4) (n+5))
              (relation (n+3) (n+4))))))))))

def equalityClause (a r s n : Nat) := atomClause 0 a r s eq n
def membershipClause (a r s n : Nat) := atomClause 1 a r s mem n

theorem agreeRead {a s t : T} (A : Name a) (S : Name s) (U : Name t)
    (i : T) (I : Name i) :
    (kit.agree A S U i I).val = agree A.val S.val U.val I.val := by
  change all I.val (all (I.val+1)
    (imp (conj (neg (eq A.val I.val))
      (kit.entry S I (next I) (inc (inc i)) (next (next I))).val)
      (kit.entry U I (next I) (inc (inc i)) (next (next I))).val)) = _
  simp only [entryRead]
  rfl

theorem transportRead {e a s t : T} (E : Name e) (A : Name a)
    (S : Name s) (U : Name t) (i : T) (I : Name i) :
    (kit.transPort E A S U i I).val = transport E.val A.val S.val U.val I.val := by
  let i₁ := inc i
  let i₂ := inc i₁
  let i₃ := inc i₂
  let I₁ := next I
  let I₂ := next I₁
  let I₃ := next I₂
  change all I.val (imp (mem I.val A.val)
    (ex I₁.val (ex I₂.val
      (conj (kit.entry S I I₁ i₃ I₃).val
        (conj (kit.entry U I I₂ i₃ I₃).val
          (kit.entry E I₁ I₂ i₃ I₃).val))))) = _
  simp only [entryRead]
  rfl

private theorem atomRead (k : Nat) {a r s : T} (A : Name a) (R : Name r) (S : Name s)
    {rel : T → T → Z}
    (H : ∀ x, Name x → ∀ y, Name y → Exact (rel x y))
    (relation : Nat → Nat → Formula)
    (hrel : ∀ (x : T) (X : Name x) (y : T) (Y : Name y) (j : T) (J : Name j),
      (H x X y Y j J).val = relation X.val Y.val)
    (i : T) (I : Name i) :
    (kit.atom A R S k (rel := rel) H i I).val =
      atomClause k A.val R.val S.val relation I.val := by
  let i₁ := inc i
  let i₂ := inc i₁
  let i₃ := inc i₂
  let i₄ := inc i₃
  let i₅ := inc i₄
  let I₁ := next I
  let I₂ := next I₁
  let I₃ := next I₂
  let I₄ := next I₃
  let I₅ := next I₄
  change all I.val (all I₁.val (all I₂.val
    (imp (conj (mem I.val A.val) (conj (mem I₁.val A.val)
      (kit.bin k I₂ I I₁ i₃ I₃).val))
      (iff (kit.entry R I₂ S i₃ I₃).val
        (ex I₃.val (ex I₄.val
          (conj (kit.entry S I I₃ i₅ I₅).val
            (conj (kit.entry S I₁ I₄ i₅ I₅).val
              (H i₃ I₃ i₄ I₄ i₅ I₅).val)))))))) = _
  simp only [binaryRead,entryRead,hrel]
  rfl

theorem equalityRead {a r s : T} (A : Name a) (R : Name r) (S : Name s)
    (i : T) (I : Name i) :
    (kit.atom A R S 0 (rel := LaverReflection.eqZ)
      (fun _ X _ Y => kit.eqn X Y) i I).val =
      equalityClause A.val R.val S.val I.val :=
  atomRead 0 A R S (rel := LaverReflection.eqZ) (fun _ X _ Y => kit.eqn X Y) eq
    (by intro x X y Y j J; rfl) i I

theorem membershipRead {a r s : T} (A : Name a) (R : Name r) (S : Name s)
    (i : T) (I : Name i) :
    (kit.atom A R S 1 (rel := LaverReflection.memZ)
      (fun _ X _ Y => kit.mem X Y) i I).val =
      membershipClause A.val R.val S.val I.val :=
  atomRead 1 A R S (rel := LaverReflection.memZ) (fun _ X _ Y => kit.mem X Y) mem
    (by intro x X y Y j J; rfl) i I

theorem agreeIndices {σ τ : Nat → Nat} {i s t i' s' t' n m : Nat}
    (hi : i < n) (hs : s < n) (ht : t < n)
    (hi' : i' < m) (hs' : s' < m) (ht' : t' < m)
    (sameI : σ i = τ i') (sameS : σ s = τ s') (sameT : σ t = τ t') :
    indices σ (agree i s t n) = indices τ (agree i' s' t' m) := by
  unfold agree
  apply allIndices
  apply allIndices
  apply impIndices
  · apply conjIndices
    · exact negIndices (eqIndices (oldAt hi hi' sameI 2)
        (freshAt n m σ τ 2 0 (by decide)))
    · exact entryIndices
        (f := s) (x := n) (y := n+1) (f' := s') (x' := m) (y' := m+1)
        (n := n+2) (m := m+2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (oldAt hs hs' sameS 2)
        (freshAt n m σ τ 2 0 (by decide))
        (freshAt n m σ τ 2 1 (by decide))
  · exact entryIndices
      (f := t) (x := n) (y := n+1) (f' := t') (x' := m) (y' := m+1)
      (n := n+2) (m := m+2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (oldAt ht ht' sameT 2)
      (freshAt n m σ τ 2 0 (by decide))
      (freshAt n m σ τ 2 1 (by decide))

theorem transportIndices {σ τ : Nat → Nat} {e a s t e' a' s' t' n m : Nat}
    (he : e < n) (ha : a < n) (hs : s < n) (ht : t < n)
    (he' : e' < m) (ha' : a' < m) (hs' : s' < m) (ht' : t' < m)
    (sameE : σ e = τ e') (sameA : σ a = τ a')
    (sameS : σ s = τ s') (sameT : σ t = τ t') :
    indices σ (transport e a s t n) = indices τ (transport e' a' s' t' m) := by
  unfold transport
  apply allIndices
  apply impIndices
  · exact memIndices (freshAt n m σ τ 1 0 (by decide)) (oldAt ha ha' sameA 1)
  · apply exIndices
    apply exIndices
    apply conjIndices
    · exact entryIndices
        (f := s) (x := n) (y := n+1) (f' := s') (x' := m) (y' := m+1)
        (n := n+3) (m := m+3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (oldAt hs hs' sameS 3)
        (freshAt n m σ τ 3 0 (by decide))
        (freshAt n m σ τ 3 1 (by decide))
    · apply conjIndices
      · exact entryIndices
          (f := t) (x := n) (y := n+2) (f' := t') (x' := m) (y' := m+2)
          (n := n+3) (m := m+3)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (oldAt ht ht' sameT 3)
          (freshAt n m σ τ 3 0 (by decide))
          (freshAt n m σ τ 3 2 (by decide))
      · exact entryIndices
          (f := e) (x := n+1) (y := n+2) (f' := e') (x' := m+1) (y' := m+2)
          (n := n+3) (m := m+3)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (oldAt he he' sameE 3)
          (freshAt n m σ τ 3 1 (by decide))
          (freshAt n m σ τ 3 2 (by decide))

private theorem atomIndices (k : Nat)
    {relation relation' : Nat → Nat → Formula}
    {σ τ : Nat → Nat} {a r s a' r' s' n m : Nat}
    (ha : a < n) (hr : r < n) (hs : s < n)
    (ha' : a' < m) (hr' : r' < m) (hs' : s' < m)
    (sameA : σ a = τ a') (sameR : σ r = τ r') (sameS : σ s = τ s')
    (sameRelation : indices (under n σ 5) (relation (n+3) (n+4)) =
      indices (under m τ 5) (relation' (m+3) (m+4))) :
    indices σ (atomClause k a r s relation n) =
      indices τ (atomClause k a' r' s' relation' m) := by
  unfold atomClause
  apply allIndices
  apply allIndices
  apply allIndices
  apply impIndices
  · apply conjIndices
    · exact memIndices (freshAt n m σ τ 3 0 (by decide)) (oldAt ha ha' sameA 3)
    · apply conjIndices
      · exact memIndices (freshAt n m σ τ 3 1 (by decide)) (oldAt ha ha' sameA 3)
      · exact binaryIndices k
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
        (oldAt hr hr' sameR 3)
        (freshAt n m σ τ 3 2 (by decide))
        (oldAt hs hs' sameS 3)
    · apply exIndices
      apply exIndices
      apply conjIndices
      · exact entryIndices
          (f := s) (x := n) (y := n+3) (f' := s') (x' := m) (y' := m+3)
          (n := n+5) (m := m+5)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (oldAt hs hs' sameS 5)
          (freshAt n m σ τ 5 0 (by decide))
          (freshAt n m σ τ 5 3 (by decide))
      · apply conjIndices
        · exact entryIndices
            (f := s) (x := n+1) (y := n+4) (f' := s') (x' := m+1) (y' := m+4)
            (n := n+5) (m := m+5)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (oldAt hs hs' sameS 5)
            (freshAt n m σ τ 5 1 (by decide))
            (freshAt n m σ τ 5 4 (by decide))
        · exact sameRelation

theorem equalityIndices {σ τ : Nat → Nat} {a r s a' r' s' n m : Nat}
    (ha : a < n) (hr : r < n) (hs : s < n)
    (ha' : a' < m) (hr' : r' < m) (hs' : s' < m)
    (sameA : σ a = τ a') (sameR : σ r = τ r') (sameS : σ s = τ s') :
    indices σ (equalityClause a r s n) = indices τ (equalityClause a' r' s' m) :=
  atomIndices 0 (relation := eq) (relation' := eq) ha hr hs ha' hr' hs' sameA sameR sameS
    (eqIndices (freshAt n m σ τ 5 3 (by decide)) (freshAt n m σ τ 5 4 (by decide)))

theorem membershipIndices {σ τ : Nat → Nat} {a r s a' r' s' n m : Nat}
    (ha : a < n) (hr : r < n) (hs : s < n)
    (ha' : a' < m) (hr' : r' < m) (hs' : s' < m)
    (sameA : σ a = τ a') (sameR : σ r = τ r') (sameS : σ s = τ s') :
    indices σ (membershipClause a r s n) = indices τ (membershipClause a' r' s' m) :=
  atomIndices 1 (relation := mem) (relation' := mem) ha hr hs ha' hr' hs' sameA sameR sameS
    (memIndices (freshAt n m σ τ 5 3 (by decide)) (freshAt n m σ τ 5 4 (by decide)))

#print axioms agreeRead
#print axioms equalityRead
#print axioms membershipRead
#print axioms transportRead
#print axioms agreeIndices
#print axioms equalityIndices
#print axioms membershipIndices
#print axioms transportIndices
end LTF.B.FromTape.Body.Normal.Indexed
