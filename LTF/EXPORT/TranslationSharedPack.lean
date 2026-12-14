import LTF.EXPORT.TranslationLocalization

/-! Pack a literal finite matrix and an arbitrary internally checked
numeral at one shared variable. Only the stated forward replacement
certificate is consumed; the numeral itself is never renamed. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model LTF.B.Recode
open LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
variable {M : Type} [Ops M] [IsPA M]

private theorem fromBuilt {a b : M} (wa : Formed a) (wb : Formed b) (h : Built b) :
    Implies a b := ⟨wa,wb,builtMP (builtK wb wa) h⟩

theorem sharedPack (x r : M) (different : x ≠ r) {p P Q : M}
    (np : Named x p) (wP : Formed P) (wQ : Formed Q)
    (_sP : Self P) (sQ : Self Q) (freshP : Absent P r) (freshQ : Absent Q x)
    (replacement : Replaced P x r Q) :
    Implies (exAnd x p P) (exAnd r (localize x r p) Q) := by
  have we : Formed (eqCode x r) := Formed.equal x r
  have wr : Formed (eqCode x x) := Formed.equal x x
  have wa : Formed (andCode p P) := np.1.conj wP
  have wep : Formed (andCode (eqCode x r) p) := we.conj np.1
  have localNamed : Named r (localize x r p) := localizeNamed np
  have wt : Formed (exAnd r (localize x r p) Q) :=
    Formed.exAnd r localNamed.1 wQ
  have eqChange : Replaced (eqCode x r) r x (eqCode x x) :=
    Replaced.atom 0 (.inl rfl) (.inr ⟨different,rfl⟩) (.inl ⟨rfl,rfl⟩)
  have keepP : Replaced p r x p :=
    Replaced.absent (np.2.2 r (Ne.symm different)) x
  have keepMatrix : Replaced P r x P := Replaced.absent freshP x
  have keepBoth : Replaced (andCode p P) r x (andCode p P) :=
    (keepP.arrow keepMatrix.not).not
  have introduce : Implies (andCode (eqCode x x) (andCode p P))
      (exAnd r (eqCode x r) (andCode p P)) :=
    Implies.exIntro (we.conj wa) (wr.conj wa) ((eqChange.arrow keepBoth.not).not)
  have seed : Implies (andCode p P) (andCode (eqCode x x) (andCode p P)) :=
    (fromBuilt wa wr (builtRefl x)).pair (Implies.refl wa)
  have equal := Implies.left we wa
  have both := Implies.right we wa
  have numeral := both.trans (Implies.left np.1 wP)
  have matrix := both.trans (Implies.right np.1 wP)
  have transported := (equal.pair matrix).trans (Implies.replace wP wQ replacement)
  have localIntro : Implies (andCode (eqCode x r) p) (localize x r p) :=
    Implies.exIntro wep wep (((Self.equal x r).conj np.2.1) x)
  have localized := (equal.pair numeral).trans localIntro
  have targetIntro : Implies (andCode (localize x r p) Q)
      (exAnd r (localize x r p) Q) :=
    Implies.exIntro (localNamed.1.conj wQ) (localNamed.1.conj wQ)
      ((localNamed.2.1.conj sQ) r)
  have body : Implies (andCode (eqCode x r) (andCode p P))
      (exAnd r (localize x r p) Q) :=
    (localized.pair transported).trans targetIntro
  have removeR := Implies.exAndElim r body ((Absent.bound r _).not)
  have output := seed.trans (introduce.trans removeR)
  have freeTarget : Absent (exAnd r (localize x r p) Q) x :=
    Absent.exAnd r ((Absent.bound x _).not) freshQ
  exact Implies.exAndElim x output freeTarget

#print axioms sharedPack
end LTF.EXPORT.Translation
