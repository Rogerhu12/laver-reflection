import LTF.I.Integration
import LTF.I.PeriodPA
import LTF.I.Range
import LTF.I.References

/-! Reproduce the types and trust boundary of the package. -/
namespace LTF.I
#check assembleAll
#check assemble
#check upperFromZF
#check Instance.singleton
#check reflection_spec
#check Translate.ordinaryTotal
#check Translate.ordinary_output
#check ordinary_check
#check backend_check
#check instance_check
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
#print axioms Translate.ordinaryTotal
#print axioms Translate.ordinary_output
#print axioms ordinary_check
#print axioms backend_check
#print axioms instance_check
#print axioms Query.qualify
#print axioms Levels.represent
#print axioms Instruction.classify
#print axioms Instruction.schemeAt_line
#print axioms Tables.columnPA
#print axioms Tables.periodPA

-- I4. The full MP suffix claim is distinguished from the component rule.
#check References.scannedPA
#print axioms References.scannedPA
#check References.scannedPrior
#print axioms References.scannedPrior
#check References.directMP
#print axioms References.directMP
#check References.genReferences
#print axioms References.genReferences
#check References.genPrior
#print axioms References.genPrior
#check References.decomposedPA
#print axioms References.decomposedPA
#check References.mpSuffixPrior
#print axioms References.mpSuffixPrior
#check References.sequent_iff_carry
#print axioms References.sequent_iff_carry
#check References.mpPrior
#print axioms References.mpPrior
#check References.segmentMP
#print axioms References.segmentMP
#check References.applySegment
#print axioms References.applySegment
#check References.generalizeSegment
#print axioms References.generalizeSegment
#check References.interpret
#print axioms References.interpret
#check References.Segment.wire
#print axioms References.Segment.wire
#check References.fixedCarry_eval
#print axioms References.fixedCarry_eval
#check References.mixedCarry_eval
#print axioms References.mixedCarry_eval
end LTF.I

#check LTF.I.upperFromZF
#print axioms LTF.I.upperFromZF
#check LTF.I.assemble
#print axioms LTF.I.assemble
#check LTF.I.assembleAll
#print axioms LTF.I.assembleAll
#check LTF.I.ordinary_check
#print axioms LTF.I.ordinary_check
#check LTF.I.backend_check
#print axioms LTF.I.backend_check
#check LTF.I.instance_check
#print axioms LTF.I.instance_check
#check LTF.I.Lines.conclude
#print axioms LTF.I.Lines.conclude
