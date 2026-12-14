import LTF.EXPORT.TranslationNames
import LTF.EXPORT.TranslationLogic

/-! Bound-name changes for arbitrary internal names. These deductions
write independent substitution and quantifier rows; they do not
restrict the names to external natural-number literals. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
open LTF.B.FromTape.Translate
variable {M : Type} [Ops M] [IsPA M]

private theorem changeBound (i j : M) : NameChange i j i j :=
  Or.inl ⟨rfl,rfl⟩

private theorem keepName {i j x : M} (h : i ≠ x) : NameChange i j x x :=
  Or.inr ⟨Ne.symm h,rfl⟩

theorem emptyAlpha (x i j : M) (hi : i ≠ x) (hj : j ≠ x) :
    Implies (universal i (notCode (memCode i x)))
      (universal j (notCode (memCode j x))) := by
  classical
  by_cases same : i = j
  · subst j
    exact Implies.refl (Formed.all i (Formed.member i x).not)
  · have r : Replaced (memCode i x) i j (memCode j x) :=
      Replaced.atom 1 (Or.inr rfl) (changeBound i j) (keepName hi)
    have fresh : Absent (universal i (notCode (memCode i x))) j :=
      Absent.all i (Absent.member same (Ne.symm hj)).not
    exact Implies.alphaAll (Formed.member i x).not (Formed.member j x).not r.not fresh

private def successorBody (x y i : M) :=
  let p := memCode i y
  let q := arrow (notCode (memCode i x)) (eqCode i x)
  andCode (arrow p q) (arrow q p)

private theorem successorBodyFormed (x y i : M) : Formed (successorBody x y i) := by
  have p := Formed.member i y
  have q := (Formed.member i x).not.arrow (Formed.equal i x)
  exact (p.arrow q).conj (q.arrow p)

private theorem successorBodyReplaced (x y i j : M) (hix : i ≠ x) (hiy : i ≠ y) :
    Replaced (successorBody x y i) i j (successorBody x y j) := by
  have px : Replaced (memCode i x) i j (memCode j x) :=
    Replaced.atom 1 (Or.inr rfl) (changeBound i j) (keepName hix)
  have py : Replaced (memCode i y) i j (memCode j y) :=
    Replaced.atom 1 (Or.inr rfl) (changeBound i j) (keepName hiy)
  have ex : Replaced (eqCode i x) i j (eqCode j x) :=
    Replaced.atom 0 (Or.inl rfl) (changeBound i j) (keepName hix)
  have q := px.not.arrow ex
  exact ((py.arrow q).arrow (q.arrow py).not).not

theorem succAlpha (x y i j : M) (hix : i ≠ x) (hiy : i ≠ y)
    (hjx : j ≠ x) (hjy : j ≠ y) :
    Implies (Graph.succZ x y i) (Graph.succZ x y j) := by
  classical
  by_cases same : i = j
  · subst j
    exact Implies.refl (successorFormed x y i)
  · exact Implies.alphaAll (successorBodyFormed x y i) (successorBodyFormed x y j)
      (successorBodyReplaced x y i j hix hiy)
      (successorAbsent x y i j (Ne.symm hjx) (Ne.symm hjy))

#check emptyAlpha
#check succAlpha
#print axioms emptyAlpha
#print axioms succAlpha

end LTF.EXPORT.Translation
