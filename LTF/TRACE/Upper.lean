import LTF.TRACE.Check
import LTF.PERIOD.Audit

/-! The pure ZF upper tape with the independently checked arithmetic
readout. The implementation reflection theorem and the independent
statement are kept as distinct consumers. -/
namespace LTF.TRACE
open LTF.C.Hilbert

def input : B.UpperInput := upper PERIOD.readout

theorem checkedInput :
    B.check .zf input.tape (B.X.upper B.embedding B.sigmaHat) = true :=
  input.correct

theorem pureInput : B.uses input.tape = [] :=
  B.pure_uses (B.check_iff.mp checkedInput).1

theorem proofCode :
    B.Prf .zf (B.tapeCode input.tape) (B.X.upper B.embedding B.sigmaHat).code = true := by
  rw [B.Prf_code]
  exact checkedInput

/-- Primitive recursive generation and checking over Lean's natural numbers. -/
theorem numeralInstances : B.BasicPR (B.d input) ∧ ∀ k,
    B.Prf_TE (B.d input k) (B.sigmaCode k) = true ∧
    B.uses (B.generate input k) = [k+2] :=
  B.concrete_numeric input

/-- Uniform PA derivations for the same generated proof and conclusion. -/
theorem internalInstances :
    Laver.Arith.PA (B.withTarget.certified input) ∧
    Laver.Arith.PA (B.withLast.certified input) :=
  ⟨B.target_PA input, B.finalRows_PA input⟩

#check numeralInstances
#check internalInstances
#print axioms numeralInstances
#print axioms internalInstances

theorem implementationUpper :
    Laver.Arith.PA (.imp I.reflection Laver.Arith.ltSentence) :=
  I.upperFromZF (show I.FixedProof from ⟨input⟩)

theorem independentUpper (writer : A.Period.Tape input) :
    Laver.Arith.PA (.imp LaverReflection.RFN LaverReflection.LT) :=
  A.Period.upper input writer

example : B.UpperInput := input
example : input = Direct.withTail segment PERIOD.readout := rfl

/-- The joined consumer and the direct consumer use the same pure ZF tape. -/
theorem joinedInput : input = PERIOD.joinedUpper geometry := rfl

example : Laver.Arith.PA (.imp I.reflection Laver.Arith.ltSentence) :=
  PERIOD.joinedConsumer geometry

#print axioms joinedInput

#check input
#check proofCode
#check implementationUpper
#check independentUpper
#print axioms input
#print axioms checkedInput
#print axioms pureInput
#print axioms proofCode
#print axioms implementationUpper
#print axioms independentUpper
end LTF.TRACE
