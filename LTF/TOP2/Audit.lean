import LTF.TOP2.LanguageHistory
import LTF.TOP2.InterfaceTag
import LTF.TOP2.LabelSyntax
import LTF.TOP2.InterfaceComponent
import LTF.TOP2.LabelMatrices
import LTF.TOP2.LanguageSourcePA
import LTF.TOP2.InterfacePadding
import LTF.TOP2.LabelBounds
import LTF.TOP2.LanguageLabelPA
import LTF.TOP2.InterfaceTen
import LTF.TOP2.LanguageLabel
import LTF.TOP2.InterfaceTyped
import LTF.TOP2.RecordFailure
import LTF.TOP2.LanguageSigns
import LTF.TOP2.InterfacePA
import LTF.TOP2.TableArena
import LTF.TOP2.QuotientSeparation
import LTF.TOP2.LanguageCompare
import LTF.TOP2.TableCoding
import LTF.TOP2.TableShift
import LTF.TOP2.QuotientPower
import LTF.TOP2.QuotientReading

/-! The literal templates, internal constructions and representation inputs. -/
#check LTF.TOP2.holds_language
#check LTF.TOP2.holds_tarski
#check LTF.TOP2.languageOfSeparation
#check LTF.TOP2.tableCutsOfSeparation
#check LTF.TOP2.fullTableOfBox
#check LTF.TOP2.rankMember
#check LTF.TOP2.Assignments.ofRows
#check LTF.TOP2.Update.bothPA
#check LTF.TOP2.lowSourceOfStage
#check LTF.TOP2.TableShift.tables
#check LTF.TOP2.Quotient.arenaPowers
#check LTF.TOP2.Interpretation.Realization.reading
#print axioms LTF.TOP2.fullTableOfBox
#print axioms LTF.TOP2.tableCutsOfSeparation
#print axioms LTF.TOP2.rankMember
#print axioms LTF.TOP2.Update.bothPA
#print axioms LTF.TOP2.TableShift.tables
#print axioms LTF.TOP2.Quotient.arenaPowers
#print axioms LTF.TOP2.Interpretation.Realization.reading

#check LTF.TOP2.Interpretation.readingRaw
#print axioms LTF.TOP2.Interpretation.readingRaw
#print axioms LTF.TOP2.Interpretation.noFixedReading

#check LTF.TOP2.Interface.components
#check LTF.TOP2.Interface.tableProof
#print axioms LTF.TOP2.Interface.hidden
#print axioms LTF.TOP2.TableArena.existsTests
#print axioms LTF.TOP2.Quotient.quotientSeparation

#check LTF.TOP2.Interface.componentsOfRaw
#print axioms LTF.TOP2.Interface.componentsOfRaw
#print axioms LTF.TOP2.Quotient.levelOfSeparation

#check LTF.TOP2.Interface.RawPA.components
#print axioms LTF.TOP2.Interface.RawPA.components

#check LTF.TOP2.Assignments.inLimit
#check LTF.TOP2.tablesAtLimits
#print axioms LTF.TOP2.Assignments.inLimit
#print axioms LTF.TOP2.tablesAtLimits

#check LTF.TOP2.Interface.rawTableMatrices_length
#check LTF.TOP2.Interface.RawPA.fixedComponents
#print axioms LTF.TOP2.Quotient.levelOfTests
#print axioms LTF.TOP2.Quotient.quotientSeparationOfTests
#print axioms LTF.TOP2.Interface.RawPA.fixedComponents

#check LTF.TOP2.RecordCuts.quotientPreserves
#check LTF.TOP2.RecordCuts.rawTests
#check LTF.TOP2.RecordSigns.common
#check LTF.TOP2.RecordSigns.ofCutoff
#print axioms LTF.TOP2.RecordCuts.correct
#print axioms LTF.TOP2.RecordCuts.support
#print axioms LTF.TOP2.RecordSigns.common
#print axioms LTF.TOP2.RecordSigns.ofCutoff

#check LTF.TOP2.TableSeparation.pairs
#check LTF.TOP2.tablesOfTests
#check LTF.TOP2.RecordView.qualified
#check LTF.TOP2.RecordView.compare
#check LTF.TOP2.RecordSigns.conflictOfFailure
#check LTF.TOP2.RecordSigns.ofReadback
#print axioms LTF.TOP2.TableSeparation.pairs
#print axioms LTF.TOP2.tablesOfTests
#print axioms LTF.TOP2.RecordView.qualified
#print axioms LTF.TOP2.RecordView.compare
#print axioms LTF.TOP2.RecordSigns.ofReadback

#check LTF.TOP2.Interface.componentsOfTests
#check LTF.TOP2.Interface.Typed.Laws.reading
#check LTF.TOP2.Interface.Typed.adjacent
#check LTF.TOP2.Interface.Typed.input_iff
#print axioms LTF.TOP2.Interface.componentsOfTests
#print axioms LTF.TOP2.Interface.Typed.Laws.reading
#print axioms LTF.TOP2.Interface.Typed.adjacent
#print axioms LTF.TOP2.Interface.Typed.input_iff
#print axioms LTF.TOP2.Interface.Typed.components

#check LTF.TOP2.SixSeparation.withRows
#check LTF.TOP2.Interface.rawTenMatrices_length
#check LTF.TOP2.Interface.supportOfTen
#check LTF.TOP2.RecordLabel.project_label
#check LTF.TOP2.RecordLabel.held
#print axioms LTF.TOP2.emptyOfLevel
#print axioms LTF.TOP2.SixSeparation.withRows
#print axioms LTF.TOP2.Interface.supportOfTen
#print axioms LTF.TOP2.RecordLabel.qualified
#print axioms LTF.TOP2.RecordLabel.held
#print axioms LTF.TOP2.RecordLabel.read_eq

#check LTF.TOP2.Interface.Pullback.components
#check LTF.TOP2.Interface.Padding.Component.seven
#check LTF.TOP2.Interface.Padding.seven
#check LTF.TOP2.LabelOperation.internal
#check LTF.TOP2.LabelOperation.tableProof
#print axioms LTF.TOP2.Interface.Pullback.components
#print axioms LTF.TOP2.Interface.Padding.Component.separation
#print axioms LTF.TOP2.Interface.Padding.seven
#print axioms LTF.TOP2.LabelOperation.internal
#print axioms LTF.TOP2.LabelOperation.tableProof

#check LTF.TOP2.LabelPA.selected
#check LTF.TOP2.LabelPA.bitAt
#check LTF.TOP2.SourcePA.code_inj
#check LTF.TOP2.SourcePA.selected
#print axioms LTF.TOP2.LabelPA.selected
#print axioms LTF.TOP2.LabelPA.bitAt
#print axioms LTF.TOP2.SourcePA.code_inj
#print axioms LTF.TOP2.SourcePA.reindex
#print axioms LTF.TOP2.SourcePA.selected

#check LTF.TOP2.Interface.Padding.Source.closed
#check LTF.TOP2.Interface.Padding.Source.laws
#check LTF.TOP2.Interface.Padding.Source.components
#check LTF.TOP2.LabelMatrices.sat_matrices
#check LTF.TOP2.LabelMatrices.table
#check LTF.TOP2.LabelMatrices.observed
#print axioms LTF.TOP2.Interface.Padding.Source.closed
#print axioms LTF.TOP2.Interface.Padding.Source.laws
#print axioms LTF.TOP2.Interface.Padding.Source.components
#print axioms LTF.TOP2.LabelMatrices.same_matrices
#print axioms LTF.TOP2.LabelMatrices.sat_matrices
#print axioms LTF.TOP2.LabelMatrices.table
#print axioms LTF.TOP2.LabelMatrices.observed

#check LTF.TOP2.LabelOperation.internalAt
#check LTF.TOP2.LabelHistory.recordRequest
#check LTF.TOP2.LabelHistory.selected
#check LTF.TOP2.TagTest.defined
#check LTF.TOP2.TagTest.ten
#check LTF.TOP2.Interface.Tag.components
#check LTF.TOP2.LabelSyntax.sat_matrices
#check LTF.TOP2.LabelSyntax.lookup
#print axioms LTF.TOP2.LabelHistory.recordRequest
#print axioms LTF.TOP2.LabelHistory.observed
#print axioms LTF.TOP2.LabelHistory.selected
#print axioms LTF.TOP2.TagTest.defined
#print axioms LTF.TOP2.TagTest.atName
#print axioms LTF.TOP2.TagTest.ten
#print axioms LTF.TOP2.Interface.Tag.input
#print axioms LTF.TOP2.Interface.Tag.components
#print axioms LTF.TOP2.LabelSyntax.sat_evaluator
#print axioms LTF.TOP2.LabelSyntax.lookup
