import LTF.EXPORT.TranslationAtoms

/-! Localize the zero numeral at an arbitrary internal output name.
The temporary binder is S z, so substitution also works when z = 2. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
open LTF.B.FromTape.Translate
variable {M : Type} [Ops M] [IsPA M]

private def emptyWith (i x : M) := universal i (notCode (memCode i x))

private theorem emptyWithFormed (i x : M) : Formed (emptyWith i x) :=
  Formed.all i (Formed.member i x).not

private theorem emptyWithReplaced (x z i : M) (ix : i ≠ x) (iz : i ≠ z) :
    Replaced (emptyWith i x) x z (emptyWith i z) := by
  have r : Replaced (memCode i x) x z (memCode i z) :=
    Replaced.atom 1 (Or.inr rfl) (Or.inr ⟨ix,rfl⟩) (Or.inl ⟨rfl,rfl⟩)
  exact Replaced.all ix iz r.not

private theorem different {x y : M} (h : lt x y) : x ≠ y := by
  intro e
  rw [e] at h
  exact lt_irrefl y h

private theorem names {x z : M} (small : lt x (num 2)) (bound : ¬ lt z (num 2)) :
    num 2 ≠ x ∧ S z ≠ x ∧ S z ≠ z ∧ x ≠ z := by
  have lower : lt x z := lt_of_lt_of_le small (le_of_not_lt bound)
  exact ⟨Ne.symm (different small),Ne.symm (different (lt_trans lower (lt_succ_self z))),
    Ne.symm (different (lt_succ_self z)),different lower⟩

private theorem zeroAtOutput {x z : M} (small : lt x (num 2)) (bound : ¬ lt z (num 2)) :
    Implies (exAnd x (eqCode x z) (emptyCode x)) (emptyAt z) := by
  obtain ⟨two,high,above,far⟩ := names small bound
  have rename := emptyAlpha x (num 2) (S z) two high
  have equal := Implies.refl (Formed.equal x z)
  have substitute := Implies.replace (emptyWithFormed (S z) x) (emptyWithFormed (S z) z)
    (emptyWithReplaced x z (S z) high above)
  have convertedBody := (equal.conj rename).trans substitute
  exact Implies.exAndElim x convertedBody ((emptyNamed z).2.2 x far)

private theorem zeroAtInput {x z : M} (small : lt x (num 2)) (bound : ¬ lt z (num 2)) :
    Implies (emptyAt z) (exAnd x (eqCode x z) (emptyCode x)) := by
  obtain ⟨two,high,above,far⟩ := names small bound
  have wa : Formed (emptyWith (S z) x) := emptyWithFormed (S z) x
  have wz : Formed (emptyAt z) := (emptyNamed z).1
  have we : Formed (eqCode x z) := Formed.equal x z
  have wr : Formed (eqCode z z) := Formed.equal z z
  have eqReplace : Replaced (eqCode x z) x z (eqCode z z) :=
    Replaced.atom 0 (Or.inl rfl) (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨Ne.symm far,rfl⟩)
  have valueReplace := emptyWithReplaced x z (S z) high above
  have joinedReplace :
      Replaced (andCode (eqCode x z) (emptyWith (S z) x)) x z
        (andCode (eqCode z z) (emptyAt z)) :=
    (eqReplace.arrow valueReplace.not).not
  have witnessIntro := Implies.exIntro (we.conj wa) (wr.conj wz) joinedReplace
  have reflexive : Implies (emptyAt z) (eqCode z z) :=
    ⟨wz,wr,builtMP (builtK wr wz) (builtRefl z)⟩
  have witnessed := (reflexive.pair (Implies.refl wz)).trans witnessIntro
  have rename := (Implies.refl we).conj (emptyAlpha x (S z) (num 2) high two)
  have self : Self (andCode (eqCode x z) (emptyCode x)) :=
    (Self.equal x z).conj (Self.all (num 2) (Self.member (num 2) x).not)
  exact witnessed.trans (Implies.move x rename self)

private theorem smallName (x : Nat) (hx : x = 0 ∨ x = 1) : lt (num x : M) (num 2) := by
  apply num_lt.mpr
  rcases hx with rfl | rfl <;> decide

theorem zeroForward (x : Nat) (z : M) (hx : x = 0 ∨ x = 1) (bound : ¬ lt z (num 2)) :
    Implies (exAnd (num x) (eqCode (num x) z) (emptyCode (num x))) (emptyAt z) :=
  zeroAtOutput (smallName x hx) bound

theorem zeroBackward (x : Nat) (z : M) (hx : x = 0 ∨ x = 1) (bound : ¬ lt z (num 2)) :
    Implies (emptyAt z) (exAnd (num x) (eqCode (num x) z) (emptyCode (num x))) :=
  zeroAtInput (smallName x hx) bound

theorem zeroBoth (x : Nat) (z : M) (hx : x = 0 ∨ x = 1) (bound : ¬ lt z (num 2)) :
    Implies (exAnd (num x) (eqCode (num x) z) (emptyCode (num x))) (emptyAt z) ∧
      Implies (emptyAt z) (exAnd (num x) (eqCode (num x) z) (emptyCode (num x))) :=
  ⟨zeroForward x z hx bound,zeroBackward x z hx bound⟩

#check zeroBoth
#print axioms zeroForward
#print axioms zeroBackward

end LTF.EXPORT.Translation
