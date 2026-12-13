import LTF.I.Integration
import LTF.I.PeriodPA

/-! Reproduce the types and trust boundary of the package. -/
namespace LTF.I
#check assembleAll
#check assemble
#check upperFromZF
#check Instance.singleton
#check reflection_spec
#check Tables.columnPA
#check Tables.periodPA
#check Query.qualify
#check Levels.represent
#check Lines.Reading.readMatrix
#print axioms assembleAll
#print axioms assemble
#print axioms upperFromZF
#print axioms substituteFixed
#print axioms reflection_spec
#print axioms Query.qualify
#print axioms Levels.represent
#print axioms Instruction.classify
#print axioms Instruction.schemeAt_line
#print axioms Tables.columnPA
#print axioms Tables.periodPA
end LTF.I
