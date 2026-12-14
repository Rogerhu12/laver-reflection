import LTF.EXPORT.SchemeBodyNormalFunction
import LTF.EXPORT.SchemeBodyNormalOrder
import LTF.B.FromTape.WitnessNormalLanguageIndex

/-! The independent language compiler reads to the shared five-tag
syntax. The finite tag index is unchanged in every clause. -/
namespace LTF.EXPORT.SchemeCode.Normal.Indexed
open LaverReflection (T inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula

abbrev finite := LTF.B.FromTape.Body.Normal.Indexed.finite
abbrev unary := LTF.B.FromTape.Body.Normal.Indexed.unary
abbrev binary := LTF.B.FromTape.Body.Normal.Indexed.binary
abbrev closedAtoms := LTF.B.FromTape.Body.Normal.Indexed.closedAtoms
abbrev closedNegation := LTF.B.FromTape.Body.Normal.Indexed.closedNegation
abbrev closedBinary := LTF.B.FromTape.Body.Normal.Indexed.closedBinary
abbrev closed := LTF.B.FromTape.Body.Normal.Indexed.closed
abbrev language := LTF.B.FromTape.Body.Normal.Indexed.language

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

#print axioms finiteRead
#print axioms closedRead
#print axioms languageRead
end LTF.EXPORT.SchemeCode.Normal.Indexed
