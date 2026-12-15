import LTF.DESCENT.Objects
import LTF.DESCENT.TrialMap
import LTF.DESCENT.TrialProject
import LTF.DESCENT.TrialInstall
import LTF.DESCENT.TrialQueue
import LTF.DESCENT.TrialOffer
import LTF.DESCENT.TrialRows
import LTF.DESCENT.TrialBook
import LTF.DESCENT.TrialPay
import LTF.DESCENT.TrialLogic
import LTF.DESCENT.TrialLogicDef
import LTF.DESCENT.TrialTrace
import LTF.DESCENT.TrialRaw
import LTF.DESCENT.RecArithmetic
import LTF.DESCENT.Fixed
import LTF.DESCENT.Schemes
import LTF.DESCENT.Context
import LTF.DESCENT.Frame
import LTF.DESCENT.Cut
import LTF.DESCENT.OneRow
import LTF.DESCENT.Negative
import LTF.TOP3.Leaf
import LTF.DESCENT.Invariant
import LTF.DESCENT.Head
import LTF.DESCENT.Profile
import LTF.DESCENT.Special
import LTF.DESCENT.Interior
import LTF.RULES.RawRec
import LTF.RULES.RawRun
import LTF.RULES.RawAccess
import LTF.RULES.RawFold
import LTF.RULES.RawFoldGraph
import LTF.RULES.RawTree
import LTF.RULES.RawWF
import LTF.RULES.RawValues
import LTF.RULES.RawSubst
import LTF.RULES.RawFormation
import LTF.RULES.RawFree
import LTF.RULES.RawFreeCases
import LTF.RULES.RawSafe
import LTF.RULES.RawTemplates
import LTF.RULES.RawTickets
import LTF.RULES.RawCatalogue
import LTF.DESCENT.Span
import LTF.DESCENT.Fresh
import LTF.DESCENT.Code
import LTF.DESCENT.Outputs
import LTF.DESCENT.World
import LTF.DESCENT.Coincidence
import LTF.DESCENT.Indices
import LTF.DESCENT.Slice
import LTF.DESCENT.Uniqueness
import LTF.DESCENT.Image
import LTF.DESCENT.Standard
import LTF.DESCENT.Adjacent
import LTF.DESCENT.Collect
import LTF.DESCENT.Reflect
import LTF.DESCENT.Quotient
import LTF.DESCENT.BasicZF
import LTF.DESCENT.ZFRun
import LTF.DESCENT.Substitution
import LTF.DESCENT.Logical
import LTF.DESCENT.Tape
import LTF.DESCENT.Soundness
import LTF.DESCENT.Bridge
import LTF.DESCENT.Tests
import LTF.DESCENT.Records
import LTF.DESCENT.LiftEnv
import LTF.DESCENT.Tarski
import LTF.DESCENT.Shift
import LTF.DESCENT.Dial
import LTF.DESCENT.Numeral
import LTF.DESCENT.Digits
import LTF.DESCENT.Value
import LTF.DESCENT.Packed
import LTF.DESCENT.Adapter
import LTF.DESCENT.Orbit
import LTF.DESCENT.Peak
import LTF.DESCENT.Motion
import LTF.DESCENT.Assembly
import LTF.DESCENT.FinalLevel
import LTF.DESCENT.History
import LTF.DESCENT.Action
import LTF.DESCENT.TopAction
import LTF.DESCENT.Initial
import LTF.DESCENT.Inductive
import LTF.DESCENT.InitialZF
import LTF.DESCENT.Travel
import LTF.DESCENT.OffsetCuts
import LTF.DESCENT.Repair
import LTF.DESCENT.RepairWF
import LTF.DESCENT.RepairOps
import LTF.DESCENT.Clip
import LTF.DESCENT.PartTruth
import LTF.DESCENT.Part
import LTF.DESCENT.OneSystem
import LTF.DESCENT.SingleTrial
import LTF.DESCENT.WitnessBlock
import LTF.DESCENT.OpenBlock
import LTF.DESCENT.MatrixProof
import LTF.DESCENT.NoAccept
import LTF.DESCENT.PeriodInput
import LTF.DESCENT.ActualMatrix
import LTF.DESCENT.Focus
import LTF.DESCENT.NumberComparison
import LTF.DESCENT.AssignmentLayout

open Laver.Arith LTF.H6.Pieces.ZF LTF.B.Raw.ZACode
open LTF.DESCENT

#check LTF.DESCENT.World.readWrapper
#print axioms LTF.DESCENT.World.readWrapper
#check LTF.DESCENT.World.unroll
#print axioms LTF.DESCENT.World.unroll
#check LTF.DESCENT.World.zeroRow
#print axioms LTF.DESCENT.World.zeroRow
#check LTF.DESCENT.World.accept
#print axioms LTF.DESCENT.World.accept
#check LTF.DESCENT.Given.split
#print axioms LTF.DESCENT.Given.split
#check LTF.DESCENT.ClosedInput.noAccept
#print axioms LTF.DESCENT.ClosedInput.noAccept
#check LTF.DESCENT.PeriodInput.witness
#print axioms LTF.DESCENT.PeriodInput.witness
#check LTF.DESCENT.ClosedInput.unrecognized
#print axioms LTF.DESCENT.ClosedInput.unrecognized
#check LTF.DESCENT.ClosedInput.extract
#print axioms LTF.DESCENT.ClosedInput.extract
#check LTF.DESCENT.ClosedInput.reject
#print axioms LTF.DESCENT.ClosedInput.reject
#check LTF.DESCENT.ClosedInput.unique
#print axioms LTF.DESCENT.ClosedInput.unique
#check LTF.DESCENT.Focused.atTrial
#print axioms LTF.DESCENT.Focused.atTrial
#check LTF.DESCENT.MatrixSupply.offset
#print axioms LTF.DESCENT.MatrixSupply.offset
#check ((fun p : MatrixSupply => offsetCase (b := fixed .union) p.offset .unions) :
    MatrixSupply → Case (fixed .union))
#check ((fun p : MatrixSupply => offsetCase (b := fixed .power) p.offset .powers) :
    MatrixSupply → Case (fixed .power))
#check ((fun p : MatrixSupply => offsetCase (b := scheme 7 sepA) p.offset .sep) :
    MatrixSupply → Case (scheme 7 sepA))
#check ((fun p : MatrixSupply => offsetCase (b := scheme 8 replA) p.offset .repl) :
    MatrixSupply → Case (scheme 8 replA))
#check ((fun p : MatrixSupply => LTF.DESCENT.offsetLine p.offset) : MatrixSupply →
    LTF.H6.Pieces.Origin (LTF.I.Instruction.zf (.var 0)))

#check LTF.DESCENT.Dial.formed
#print axioms LTF.DESCENT.Dial.formed
#check LTF.DESCENT.Slices.descending
#print axioms LTF.DESCENT.Slices.descending
#check LTF.DESCENT.Aligned.last
#print axioms LTF.DESCENT.Aligned.last
#check LTF.DESCENT.motionOfSteps
#print axioms LTF.DESCENT.motionOfSteps
#check LTF.DESCENT.topMotion
#print axioms LTF.DESCENT.topMotion
#check LTF.DESCENT.Initial.cuts
#print axioms LTF.DESCENT.Initial.cuts
#check LTF.DESCENT.Initial.inductiveRow
#print axioms LTF.DESCENT.Initial.inductiveRow
#check LTF.DESCENT.Initial.zf
#print axioms LTF.DESCENT.Initial.zf
#check LTF.DESCENT.Initial.accepts
#print axioms LTF.DESCENT.Initial.accepts
#check LTF.DESCENT.Travel.reflect
#print axioms LTF.DESCENT.Travel.reflect
#check LTF.DESCENT.cutAtZero
#print axioms LTF.DESCENT.cutAtZero
#check LTF.DESCENT.lowerCut
#print axioms LTF.DESCENT.lowerCut
#check LTF.DESCENT.ambient
#print axioms LTF.DESCENT.ambient
#check LTF.DESCENT.witnessAtZero
#print axioms LTF.DESCENT.witnessAtZero
#check LTF.DESCENT.Repair.formed
#print axioms LTF.DESCENT.Repair.formed
#check LTF.DESCENT.Repair.sameCode
#print axioms LTF.DESCENT.Repair.sameCode
#check LTF.DESCENT.World.clipMap
#print axioms LTF.DESCENT.World.clipMap
#check LTF.DESCENT.World.partAll
#print axioms LTF.DESCENT.World.partAll
#check LTF.DESCENT.World.partElementary
#print axioms LTF.DESCENT.World.partElementary
#check LTF.DESCENT.Prepared.checked
#print axioms LTF.DESCENT.Prepared.checked
#check LTF.DESCENT.Prepared.checkedFormula
#print axioms LTF.DESCENT.Prepared.checkedFormula
#check LTF.DESCENT.selectIndex
#print axioms LTF.DESCENT.selectIndex
#check LTF.DESCENT.offsetCase
#print axioms LTF.DESCENT.offsetCase
#check LTF.DESCENT.offsetLine
#print axioms LTF.DESCENT.offsetLine
#check ((fun p => offsetCase (b := fixed .union) p .unions) : OffsetSupply → Case (fixed .union))
#check ((fun p => offsetCase (b := fixed .power) p .powers) : OffsetSupply → Case (fixed .power))
#check ((fun p => offsetCase (b := scheme 7 sepA) p .sep) : OffsetSupply → Case (scheme 7 sepA))
#check ((fun p => offsetCase (b := scheme 8 replA) p .repl) : OffsetSupply → Case (scheme 8 replA))
#check (LTF.DESCENT.offsetLine : OffsetSupply →
  LTF.H6.Pieces.Origin (LTF.I.Instruction.zf (.var 0)))

#check LTF.DESCENT.World.represent
#print axioms LTF.DESCENT.World.represent
#check LTF.DESCENT.fromRecords
#print axioms LTF.DESCENT.fromRecords
#check LTF.DESCENT.LabelMap.transport
#print axioms LTF.DESCENT.LabelMap.transport
#check LTF.DESCENT.tarski
#print axioms LTF.DESCENT.tarski
#check LTF.DESCENT.reflected
#print axioms LTF.DESCENT.reflected
#check LTF.DESCENT.Dial.next
#print axioms LTF.DESCENT.Dial.next
#check LTF.DESCENT.World.NumberOps.total
#print axioms LTF.DESCENT.World.NumberOps.total
#check LTF.DESCENT.World.NumberOps.natural
#print axioms LTF.DESCENT.World.NumberOps.natural
#check LTF.DESCENT.World.presentation
#print axioms LTF.DESCENT.World.presentation
#check LTF.DESCENT.World.NumberOps.chain
#print axioms LTF.DESCENT.World.NumberOps.chain
#check LTF.DESCENT.lastIndex
#print axioms LTF.DESCENT.lastIndex
#check LTF.DESCENT.World.NumberOps.Motion.valid
#print axioms LTF.DESCENT.World.NumberOps.Motion.valid
#check LTF.DESCENT.Slices.instances
#print axioms LTF.DESCENT.Slices.instances
#check LTF.DESCENT.Readings.pure
#print axioms LTF.DESCENT.Readings.pure
#check LTF.DESCENT.Readings.realize
#print axioms LTF.DESCENT.Readings.realize
#check LTF.DESCENT.recordLine
#print axioms LTF.DESCENT.recordLine
#check (LTF.DESCENT.recordLine : RecordSupply →
  LTF.H6.Pieces.Origin (LTF.I.Instruction.zf (.var 0)))

#check LTF.DESCENT.World.substitute
#print axioms LTF.DESCENT.World.substitute
#check LTF.DESCENT.World.logical
#print axioms LTF.DESCENT.World.logical
#check LTF.DESCENT.World.sound
#print axioms LTF.DESCENT.World.sound
#check LTF.DESCENT.Slices.sound
#print axioms LTF.DESCENT.Slices.sound
#check LTF.DESCENT.refute
#print axioms LTF.DESCENT.refute
#check LTF.DESCENT.original
#print axioms LTF.DESCENT.original
#check LTF.DESCENT.line
#print axioms LTF.DESCENT.line
#check (fun a : Supply => (original a Kind.unions : Case (fixed .union)))
#check (fun a : Supply => (original a Kind.powers : Case (fixed .power)))
#check (fun a : Supply => (original a Kind.sep : Case (scheme 7 sepA)))
#check (fun a : Supply => (original a Kind.repl : Case (scheme 8 replA)))

#check LTF.DESCENT.Span.absent
#print axioms LTF.DESCENT.Span.absent
#check LTF.DESCENT.Code.readSep
#print axioms LTF.DESCENT.Code.readSep
#check LTF.DESCENT.Code.readRepl
#print axioms LTF.DESCENT.Code.readRepl
#check LTF.DESCENT.Code.closeInduction
#print axioms LTF.DESCENT.Code.closeInduction
#check LTF.DESCENT.World.agree
#print axioms LTF.DESCENT.World.agree
#check LTF.DESCENT.World.replacementAt
#print axioms LTF.DESCENT.World.replacementAt
#check LTF.DESCENT.World.separationAt
#print axioms LTF.DESCENT.World.separationAt
#check LTF.DESCENT.Adjacent.union
#print axioms LTF.DESCENT.Adjacent.union
#check LTF.DESCENT.Adjacent.power
#print axioms LTF.DESCENT.Adjacent.power
#check LTF.DESCENT.Adjacent.separation
#print axioms LTF.DESCENT.Adjacent.separation
#check LTF.DESCENT.Adjacent.replacement
#print axioms LTF.DESCENT.Adjacent.replacement
#check LTF.DESCENT.Adjacent.valid
#print axioms LTF.DESCENT.Adjacent.valid
#check LTF.DESCENT.Slices.four
#print axioms LTF.DESCENT.Slices.four
#check LTF.DESCENT.Slices.zf
#print axioms LTF.DESCENT.Slices.zf

#check (reduce Kind.unions : Case (fixed .union) ↔ lastCase (fixed .union))
#check (reduce Kind.powers : Case (fixed .power) ↔ lastCase (fixed .power))
#check (reduce Kind.sep : Case (scheme 7 sepA) ↔ lastCase (scheme 7 sepA))
#check (reduce Kind.repl : Case (scheme 8 replA) ↔ lastCase (scheme 8 replA))
#print axioms LTF.DESCENT.interiorPA
#print axioms LTF.DESCENT.reduce
#print axioms LTF.DESCENT.Translate.localOutput
#print axioms LTF.DESCENT.Kind.universal

#check (oneRow (fixed .union) : Case (fixed .union) ↔ rowGoal (fixed .union))
#check (oneRow (fixed .power) : Case (fixed .power) ↔ rowGoal (fixed .power))
#check (oneRow (scheme 7 sepA) : Case (scheme 7 sepA) ↔ rowGoal (scheme 7 sepA))
#check (oneRow (scheme 8 replA) : Case (scheme 8 replA) ↔ rowGoal (scheme 8 replA))
#check (unionPA : PA (.neg (unconditional .union)))
#check (powerPA : PA (.neg (unconditional .power)))
#check (sepPA : PA (.neg (unconditional (.sep inhabitedMatrix))))
#check (replPA : PA (.neg (unconditional (.repl nextMatrix))))
#print axioms LTF.DESCENT.obstruction

#check LTF.DESCENT.singleChecked
#print axioms LTF.DESCENT.singleChecked
#check LTF.DESCENT.tailValid
#print axioms LTF.DESCENT.tailValid
#check LTF.DESCENT.oneRow
#print axioms LTF.DESCENT.oneRow
#check LTF.DESCENT.withTailPA
#print axioms LTF.DESCENT.withTailPA
#check LTF.DESCENT.assemble
#print axioms LTF.DESCENT.assemble
#check LTF.DESCENT.checkCell
#print axioms LTF.DESCENT.checkCell
#check LTF.DESCENT.nonempty
#print axioms LTF.DESCENT.nonempty
#check LTF.DESCENT.fixedIff
#print axioms LTF.DESCENT.fixedIff
#check LTF.DESCENT.unionIff
#print axioms LTF.DESCENT.unionIff
#check LTF.DESCENT.powerIff
#print axioms LTF.DESCENT.powerIff
#check LTF.DESCENT.separationNecessary
#print axioms LTF.DESCENT.separationNecessary
#check LTF.DESCENT.replacementNecessary
#print axioms LTF.DESCENT.replacementNecessary
#check LTF.DESCENT.scopeAt
#print axioms LTF.DESCENT.scopeAt
#check LTF.DESCENT.caseIff
#print axioms LTF.DESCENT.caseIff

#check LTF.DESCENT.noUnion
#check LTF.DESCENT.noPower
#print axioms LTF.DESCENT.noUnion
#print axioms LTF.DESCENT.noPower
#check LTF.DESCENT.noSeparation
#check LTF.DESCENT.noReplacement
#print axioms LTF.DESCENT.noSeparation
#print axioms LTF.DESCENT.noReplacement
#check LTF.DESCENT.unionBoundary
#check LTF.DESCENT.powerBoundary
#check LTF.DESCENT.sepNeeded
#check LTF.DESCENT.replNeeded
#print axioms LTF.DESCENT.unionBoundary
#print axioms LTF.DESCENT.powerBoundary
#print axioms LTF.DESCENT.sepNeeded
#print axioms LTF.DESCENT.replNeeded
