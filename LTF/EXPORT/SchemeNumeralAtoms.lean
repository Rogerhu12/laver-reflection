import LTF.EXPORT.LogicalAlpha

/-! The four finite changes of the bound name used by numeral rows.
Their proofs produce independent logical rows, with no ZF premise. -/
namespace LTF.EXPORT.SchemeNumeralAtoms
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
variable {M : Type} [Ops M] [IsPA M]

def emptySource (x : Nat) : Formula := all 2 (neg (mem 2 x))

def successorSource (y x : Nat) : Formula :=
  all 2 (iff (mem 2 x) (imp (neg (mem 2 y)) (eq 2 y)))

theorem emptyValue (x : Nat) :
    (formulaCode (emptySource x) : M) = emptyCode (num x) := by
  simp only [formulaCode,emptySource,toB,codeAll,codeNot,codeMember]
  rfl

theorem successorValue (y x : Nat) :
    (formulaCode (successorSource y x) : M) = succCode (num y) (num x) := by
  simp only [formulaCode,successorSource,iff,conj,toB,
    codeAll,codeNot,codeArrow,codeMember,codeEqual]
  rfl

theorem zero0 :
    Implies (emptyCode (num 0) : M) (num (B.emptyAt 0).code) := by
  have h := alpha (M := M) 4 (emptySource 0) (fromB (B.emptyAt 0)) (by decide)
  rw [emptyValue] at h
  simpa only [formulaCode,roundtrip] using h

theorem zero1 :
    Implies (emptyCode (num 1) : M) (num (B.emptyAt 1).code) := by
  have h := alpha (M := M) 4 (emptySource 1) (fromB (B.emptyAt 1)) (by decide)
  rw [emptyValue] at h
  simpa only [formulaCode,roundtrip] using h

theorem successor10 :
    Implies (succCode (num 1) (num 0) : M) (num (B.succAt 1 0).code) := by
  have h := alpha (M := M) 16 (successorSource 1 0) (fromB (B.succAt 1 0)) (by decide)
  rw [successorValue] at h
  simpa only [formulaCode,roundtrip] using h

theorem successor01 :
    Implies (succCode (num 0) (num 1) : M) (num (B.succAt 0 1).code) := by
  have h := alpha (M := M) 16 (successorSource 0 1) (fromB (B.succAt 0 1)) (by decide)
  rw [successorValue] at h
  simpa only [formulaCode,roundtrip] using h

#check successor10
#print axioms zero0
#print axioms successor10

end LTF.EXPORT.SchemeNumeralAtoms
