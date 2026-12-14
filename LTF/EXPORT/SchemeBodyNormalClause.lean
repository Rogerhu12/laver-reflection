import LTF.EXPORT.SchemeBodyNormalLanguage
import LTF.B.FromTape.WitnessNormalClauseIndex

/-! Read the actual independent builder through shared exact syntax.
Bound-name comparisons are supplied by the common constructor lemmas. -/
namespace LTF.EXPORT.SchemeCode.Normal.Indexed
open LaverReflection (T Z inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula

abbrev agree := LTF.B.FromTape.Body.Normal.Indexed.agree
abbrev transport := LTF.B.FromTape.Body.Normal.Indexed.transport
abbrev atomClause := LTF.B.FromTape.Body.Normal.Indexed.atomClause
abbrev equalityClause := LTF.B.FromTape.Body.Normal.Indexed.equalityClause
abbrev membershipClause := LTF.B.FromTape.Body.Normal.Indexed.membershipClause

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

#print axioms agreeRead
#print axioms equalityRead
#print axioms membershipRead
#print axioms transportRead
end LTF.EXPORT.SchemeCode.Normal.Indexed
