import LTF.EXPORT.SharedOrigin
import LTF.EXPORT.SharedFixed
import LTF.EXPORT.TranslationAssemble
import LTF.EXPORT.TranslationQuote
import LTF.TRACE.Upper

/-! The fixed finite comparison, the internally uniform writer, and
the checked TRACE generator are assembled without remaining inputs.
The independent predicates are evaluated on the original arithmetic
instance and the same five slots throughout. -/
namespace LTF.EXPORT
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.A.Model LTF.B.Recode

/-- The finite ZF bridge retains the actual natural-number guard. -/
def fixedBodyTree :
    Tree (imp (fromB Translation.FixedNames.natural)
      (imp (fromB Translation.FixedNames.shifted) (fromB (Shared.body Shared.parameter)))) :=
  (Shared.Contexts.Under.weaken Shared.Origin.forward
    (Shared.Environment.natural Shared.parameter)).trans Shared.Fixed.comparison.forward

/-- Peel just the two outer implication constructors before quoting.
The three formula bodies stay opaque throughout this calculation. -/
private theorem checkedUnder {a b c : B.Fm}
    (tree : Tree (imp (fromB a) (imp (fromB b) (fromB c)))) :
    B.check .zf (LTF.C.Hilbert.compile tree).val (B.Fm.imp a (B.Fm.imp b c)) = true := by
  have h := (LTF.C.Hilbert.compile tree).property
  change B.check .zf (LTF.C.Hilbert.compile tree).val
    (B.Fm.imp (toB (fromB a)) (B.Fm.imp (toB (fromB b)) (toB (fromB c)))) = true at h
  simpa only [roundtrip] using h

theorem fixedBodyChecked :
    B.check .zf (LTF.C.Hilbert.compile fixedBodyTree).val
      (B.Fm.imp Translation.FixedNames.natural
        (B.Fm.imp Translation.FixedNames.shifted (Shared.body Shared.parameter))) = true :=
  checkedUnder fixedBodyTree

private theorem literalUnder {M : Type} [Ops M] [IsPA M] {a b c : B.Fm}
    (tree : Tree (imp (fromB a) (imp (fromB b) (fromB c)))) :
    Translation.Under (num a.code : M) (num b.code) (num c.code) := by
  have built := Ground.closedRows (M := M) (checkedUnder tree)
  rw [Logical.codeArrow,Logical.codeArrow] at built
  exact ⟨Logical.literalFormed a,Logical.literalFormed b,Logical.literalFormed c,built⟩

/-- Structural quotation turns the finite tree into the exact model
code required by the arbitrary-internal-numeral writer. -/
theorem fixedBodyBridge {M : Type} [Ops M] [IsPA M] :
    Translation.FixedBodyBridge (M := M) := by
  have h := literalUnder (M := M) fixedBodyTree
  rw [Translation.Quote.body] at h
  exact h

theorem fixedTranslation {M : Type} [Ops M] [IsPA M] :
    FixedTranslation (M := M) :=
  Translation.fixedTranslation fixedBodyBridge

theorem outputConstruction : OutputConstruction :=
  outputs TRACE.input (fun _ _ _ => fixedTranslation)

/-- Both checker predicates use the same v,u,e,[k],fixed row. -/
theorem checkedOutput {M : Type} [Ops M] [IsPA M] (k u : M)
    (hi : sat (ext u (ext k Fin.elim0))
      (A.Outer.instanceGraph A.Outer.fixed (A.Outer.single (.var 1)) (.var 0))) :
    ∃ e v, sat (outputEnv k u e v) I.Direct.independent.translate ∧
      sat (outputEnv k u e v) I.Direct.independent.proof := by
  obtain ⟨v,built,tr⟩ := outputConstruction M k u hi
  obtain ⟨e,proof⟩ := built.out u (pair k (num 0))
    (val Fin.elim0 (A.Outer.fixed : Laver.Arith.Term 0))
  exact ⟨e,v,tr e,proof⟩

theorem uniform : A.Period.Uniform :=
  uniformFrom TRACE.input (fun _ _ _ => fixedTranslation)

theorem tape : A.Period.Tape TRACE.input :=
  A.Period.tapeOfUniform TRACE.input uniform

theorem upper : Laver.Arith.PA (.imp LaverReflection.RFN LaverReflection.LT) :=
  A.Period.upper TRACE.input tape

#check fixedBodyTree
#check fixedBodyBridge
#check fixedTranslation
#check outputConstruction
#check checkedOutput
#check uniform
#check tape
#check upper
#print axioms fixedBodyTree
#print axioms fixedBodyChecked
#print axioms fixedBodyBridge
#print axioms fixedTranslation
#print axioms outputConstruction
#print axioms checkedOutput
#print axioms uniform
#print axioms tape
#print axioms upper
end LTF.EXPORT
