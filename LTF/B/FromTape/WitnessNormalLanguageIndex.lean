import LTF.B.FromTape.WitnessNormalFunctionIndex
import LTF.B.FromTape.WitnessNormalOrderIndex

/-! The finite tags and four language-closure clauses are compared
one constructor at a time. Every recursive finite tag retains the
same natural-number index on both sides. -/
namespace LTF.B.FromTape.Body.Normal.Indexed
open LaverReflection (T inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index (indices atBinder)

def finite : Nat → Nat → Nat → Formula
  | 0, a, n => empty a n
  | k+1, a, n => ex n (conj (finite k n (n+1)) (successor n a (n+1)))

def unary (k p a n : Nat) :=
  ex n (conj (finite k n (n+1)) (ordered p n a (n+1)))

def binary (k p a b n : Nat) :=
  ex n (conj (ordered n a b (n+1)) (unary k p n (n+1)))

def closedAtoms (a l n : Nat) :=
  all n (all (n+1) (all (n+2)
    (imp (conj (mem n a) (conj (mem (n+1) a)
      (imp (neg (binary 0 (n+2) n (n+1) (n+3)))
        (binary 1 (n+2) n (n+1) (n+3)))))
      (mem (n+2) l))))

def closedNegation (l n : Nat) :=
  all n (all (n+1)
    (imp (conj (mem n l) (unary 2 (n+1) n (n+2))) (mem (n+1) l)))

def closedBinary (k a b l n : Nat) :=
  all n (all (n+1) (all (n+2)
    (imp (conj (mem n a) (conj (mem (n+1) b)
      (binary k (n+2) n (n+1) (n+3)))) (mem (n+2) l))))

def closed (a l n : Nat) :=
  conj (closedAtoms a l n) (conj (closedNegation l n)
    (conj (closedBinary 3 l l l n) (closedBinary 4 a l l n)))

def language (a l n : Nat) :=
  conj (closed a l n)
    (all n (imp (closed a n (n+1)) (subset l n (n+1))))

theorem finiteRead (k : Nat) {a : T} (A : Name a) (i : T) (I : Name i) :
    (kit.fin k A i I).val = finite k A.val I.val := by
  induction k generalizing a i with
  | zero => exact emptyRead A i I
  | succ k ih =>
    change ex I.val (conj (kit.fin k I (inc i) (next I)).val
      (kit.succ I A (inc i) (next I)).val) =
      ex I.val (conj (finite k I.val (I.val+1))
        (successor I.val A.val (I.val+1)))
    rw [ih,successorRead]
    rfl

theorem unaryRead (k : Nat) {p a : T} (P : Name p) (A : Name a)
    (i : T) (I : Name i) :
    (kit.un k P A i I).val = unary k P.val A.val I.val := by
  change ex I.val (conj (kit.fin k I (inc i) (next I)).val
    (kit.op P I A (inc i) (next I)).val) = _
  rw [finiteRead,orderedRead]
  rfl

theorem binaryRead (k : Nat) {p a b : T} (P : Name p) (A : Name a) (B : Name b)
    (i : T) (I : Name i) :
    (kit.bin k P A B i I).val = binary k P.val A.val B.val I.val := by
  change ex I.val (conj (kit.op I A B (inc i) (next I)).val
    (kit.un k P I (inc i) (next I)).val) = _
  rw [orderedRead,unaryRead]
  rfl

theorem closedRead {a l : T} (A : Name a) (L : Name l)
    (i : T) (I : Name i) :
    (kit.closed A L i I).val = closed A.val L.val I.val := by
  let i₁ := inc i
  let i₂ := inc i₁
  let i₃ := inc i₂
  let I₁ := next I
  let I₂ := next I₁
  let I₃ := next I₂
  change conj
    (all I.val (all I₁.val (all I₂.val
      (imp (conj (mem I.val A.val) (conj (mem I₁.val A.val)
        (imp (neg (kit.bin 0 I₂ I I₁ i₃ I₃).val)
          (kit.bin 1 I₂ I I₁ i₃ I₃).val))) (mem I₂.val L.val)))))
    (conj
      (all I.val (all I₁.val
        (imp (conj (mem I.val L.val) (kit.un 2 I₁ I i₂ I₂).val)
          (mem I₁.val L.val))))
      (conj
        (all I.val (all I₁.val (all I₂.val
          (imp (conj (mem I.val L.val) (conj (mem I₁.val L.val)
            (kit.bin 3 I₂ I I₁ i₃ I₃).val)) (mem I₂.val L.val)))))
        (all I.val (all I₁.val (all I₂.val
          (imp (conj (mem I.val A.val) (conj (mem I₁.val L.val)
            (kit.bin 4 I₂ I I₁ i₃ I₃).val)) (mem I₂.val L.val))))))) = _
  simp only [binaryRead,unaryRead]
  rfl

theorem languageRead {a l : T} (A : Name a) (L : Name l)
    (i : T) (I : Name i) :
    (kit.lang A L i I).val = language A.val L.val I.val := by
  change conj (kit.closed A L i I).val
    (all I.val (imp (kit.closed A I (inc i) (next I)).val
      (kit.onS L (fun _ X => kit.mem X I) (inc i) (next I)).val)) = _
  rw [closedRead,closedRead,subsetRead]
  rfl

theorem finiteIndices (k : Nat) {σ τ : Nat → Nat} {a b n m : Nat}
    (ha : a < n) (hb : b < m) (same : σ a = τ b) :
    indices σ (finite k a n) = indices τ (finite k b m) := by
  induction k generalizing σ τ a b n m with
  | zero => exact emptyIndices ha hb same
  | succ k ih =>
    change indices σ (ex n (conj (finite k n (n+1)) (successor n a (n+1)))) =
      indices τ (ex m (conj (finite k m (m+1)) (successor m b (m+1))))
    apply exIndices
    apply conjIndices
    · exact ih (Nat.lt_succ_self n) (Nat.lt_succ_self m) (newName n m σ τ)
    · exact successorIndices
        (a := n) (b := a) (c := m) (d := b) (n := n+1) (m := m+1)
        (by omega) (by omega) (by omega) (by omega)
        (newName n m σ τ) (oldName ha hb same)

theorem unaryIndices (k : Nat) {σ τ : Nat → Nat} {p a p' a' n m : Nat}
    (hp : p < n) (ha : a < n) (hp' : p' < m) (ha' : a' < m)
    (sameP : σ p = τ p') (sameA : σ a = τ a') :
    indices σ (unary k p a n) = indices τ (unary k p' a' m) := by
  unfold unary
  apply exIndices
  apply conjIndices
  · exact finiteIndices k (Nat.lt_succ_self n) (Nat.lt_succ_self m)
      (newName n m σ τ)
  · exact orderedIndices
      (p := p) (x := n) (y := a) (p' := p') (x' := m) (y' := a')
      (n := n+1) (m := m+1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (oldName hp hp' sameP) (newName n m σ τ) (oldName ha ha' sameA)

theorem binaryIndices (k : Nat) {σ τ : Nat → Nat} {p a b p' a' b' n m : Nat}
    (hp : p < n) (ha : a < n) (hb : b < n)
    (hp' : p' < m) (ha' : a' < m) (hb' : b' < m)
    (sameP : σ p = τ p') (sameA : σ a = τ a') (sameB : σ b = τ b') :
    indices σ (binary k p a b n) = indices τ (binary k p' a' b' m) := by
  unfold binary
  apply exIndices
  apply conjIndices
  · exact orderedIndices
      (p := n) (x := a) (y := b) (p' := m) (x' := a') (y' := b')
      (n := n+1) (m := m+1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (newName n m σ τ) (oldName ha ha' sameA) (oldName hb hb' sameB)
  · exact unaryIndices k
      (p := p) (a := n) (p' := p') (a' := m) (n := n+1) (m := m+1)
      (by omega) (by omega) (by omega) (by omega)
      (oldName hp hp' sameP) (newName n m σ τ)

theorem closedAtomsIndices {σ τ : Nat → Nat} {a l a' l' n m : Nat}
    (ha : a < n) (hl : l < n) (ha' : a' < m) (hl' : l' < m)
    (sameA : σ a = τ a') (sameL : σ l = τ l') :
    indices σ (closedAtoms a l n) = indices τ (closedAtoms a' l' m) := by
  unfold closedAtoms
  apply allIndices
  apply allIndices
  apply allIndices
  apply impIndices
  · apply conjIndices
    · exact memIndices (freshAt n m σ τ 3 0 (by decide)) (oldAt ha ha' sameA 3)
    · apply conjIndices
      · exact memIndices (freshAt n m σ τ 3 1 (by decide)) (oldAt ha ha' sameA 3)
      · apply impIndices
        · apply negIndices
          exact binaryIndices 0
            (p := n+2) (a := n) (b := n+1) (p' := m+2) (a' := m) (b' := m+1)
            (n := n+3) (m := m+3)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (freshAt n m σ τ 3 2 (by decide))
            (freshAt n m σ τ 3 0 (by decide))
            (freshAt n m σ τ 3 1 (by decide))
        · exact binaryIndices 1
            (p := n+2) (a := n) (b := n+1) (p' := m+2) (a' := m) (b' := m+1)
            (n := n+3) (m := m+3)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (freshAt n m σ τ 3 2 (by decide))
            (freshAt n m σ τ 3 0 (by decide))
            (freshAt n m σ τ 3 1 (by decide))
  · exact memIndices (freshAt n m σ τ 3 2 (by decide)) (oldAt hl hl' sameL 3)

theorem closedNegationIndices {σ τ : Nat → Nat} {l l' n m : Nat}
    (hl : l < n) (hl' : l' < m) (sameL : σ l = τ l') :
    indices σ (closedNegation l n) = indices τ (closedNegation l' m) := by
  unfold closedNegation
  apply allIndices
  apply allIndices
  apply impIndices
  · apply conjIndices
    · exact memIndices (freshAt n m σ τ 2 0 (by decide)) (oldAt hl hl' sameL 2)
    · exact unaryIndices 2
        (p := n+1) (a := n) (p' := m+1) (a' := m) (n := n+2) (m := m+2)
        (by omega) (by omega) (by omega) (by omega)
        (freshAt n m σ τ 2 1 (by decide))
        (freshAt n m σ τ 2 0 (by decide))
  · exact memIndices (freshAt n m σ τ 2 1 (by decide)) (oldAt hl hl' sameL 2)

theorem closedBinaryIndices (k : Nat) {σ τ : Nat → Nat} {a b l a' b' l' n m : Nat}
    (ha : a < n) (hb : b < n) (hl : l < n)
    (ha' : a' < m) (hb' : b' < m) (hl' : l' < m)
    (sameA : σ a = τ a') (sameB : σ b = τ b') (sameL : σ l = τ l') :
    indices σ (closedBinary k a b l n) = indices τ (closedBinary k a' b' l' m) := by
  unfold closedBinary
  apply allIndices
  apply allIndices
  apply allIndices
  apply impIndices
  · apply conjIndices
    · exact memIndices (freshAt n m σ τ 3 0 (by decide)) (oldAt ha ha' sameA 3)
    · apply conjIndices
      · exact memIndices (freshAt n m σ τ 3 1 (by decide)) (oldAt hb hb' sameB 3)
      · exact binaryIndices k
          (p := n+2) (a := n) (b := n+1) (p' := m+2) (a' := m) (b' := m+1)
          (n := n+3) (m := m+3)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (freshAt n m σ τ 3 2 (by decide))
          (freshAt n m σ τ 3 0 (by decide))
          (freshAt n m σ τ 3 1 (by decide))
  · exact memIndices (freshAt n m σ τ 3 2 (by decide)) (oldAt hl hl' sameL 3)

theorem closedIndices {σ τ : Nat → Nat} {a l a' l' n m : Nat}
    (ha : a < n) (hl : l < n) (ha' : a' < m) (hl' : l' < m)
    (sameA : σ a = τ a') (sameL : σ l = τ l') :
    indices σ (closed a l n) = indices τ (closed a' l' m) :=
  conjIndices (closedAtomsIndices ha hl ha' hl' sameA sameL)
    (conjIndices (closedNegationIndices hl hl' sameL)
      (conjIndices (closedBinaryIndices 3 hl hl hl hl' hl' hl' sameL sameL sameL)
        (closedBinaryIndices 4 ha hl hl ha' hl' hl' sameA sameL sameL)))

theorem languageIndices {σ τ : Nat → Nat} {a l a' l' n m : Nat}
    (ha : a < n) (hl : l < n) (ha' : a' < m) (hl' : l' < m)
    (sameA : σ a = τ a') (sameL : σ l = τ l') :
    indices σ (language a l n) = indices τ (language a' l' m) := by
  unfold language
  apply conjIndices
  · exact closedIndices ha hl ha' hl' sameA sameL
  · apply allIndices
    apply impIndices
    · exact closedIndices
        (a := a) (l := n) (a' := a') (l' := m) (n := n+1) (m := m+1)
        (by omega) (by omega) (by omega) (by omega)
        (oldName ha ha' sameA) (newName n m σ τ)
    · exact subsetIndices
        (a := l) (b := n) (c := l') (d := m) (n := n+1) (m := m+1)
        (by omega) (by omega) (by omega) (by omega)
        (oldName hl hl' sameL) (newName n m σ τ)

#print axioms finiteRead
#print axioms unaryRead
#print axioms binaryRead
#print axioms closedRead
#print axioms languageRead
#print axioms finiteIndices
#print axioms languageIndices
end LTF.B.FromTape.Body.Normal.Indexed
