import LTF.SUPPLY.OutputReading
import LTF.SUPPLY.OutputCases
import LTF.SUPPLY.MatrixRelations
import LTF.SUPPLY.MatrixQuantifiers
import LTF.SUPPLY.TranslateKernels
import LTF.SUPPLY.OutputBoolean
import LTF.SUPPLY.OutputKernel
import LTF.SUPPLY.OutputName
import LTF.SUPPLY.TranslateNatural
import LTF.SUPPLY.TranslateFinite
import LTF.SUPPLY.MatrixLeaves
import LTF.SUPPLY.Stages
import LTF.SUPPLY.BlankCover
import LTF.SUPPLY.BlankUnroll
import LTF.SUPPLY.NumericGroups
import LTF.SUPPLY.Boolean
import LTF.SUPPLY.BooleanValues
import LTF.SUPPLY.BlankAssembly
import LTF.SUPPLY.BlankNames
import LTF.SUPPLY.TranslateTerms
import LTF.SUPPLY.NumericReindex

namespace LTF.SUPPLY
open Laver.Arith LTF.F.Internal

example : Proof I.Schedule.bad (Stages.live I.datum run) := live

example : Proof I.Schedule.bad
    (Stages.selected (F.Live.offer H6.test) run H6.r.plan.test) := selected

example (h : Proof I.Schedule.bad
    (Stages.missed (F.Live.offer H6.test) run H6.r.plan.test)) :
    Proof I.Schedule.bad (.all (.ex H6.r.plan.schedule.batch.cover)) :=
  missed_iff_cover.mp h

example (h : H6.r.plan.Extend) :
    Proof I.Schedule.bad (.all (.ex H6.r.plan.schedule.batch.cover)) :=
  extend_iff_cover.mp h

example (neg : Proof I.Schedule.bad (F.Live.emptySign H6.block))
    (stop : Proof I.Schedule.bad (F.Live.noOpening H6.block)) :
    Proof I.Schedule.bad (.all (.ex H6.r.plan.schedule.batch.cover)) :=
  Blank.coverOfBlank neg stop

example (read : Blank.MatrixInput) :
    Proof I.Schedule.bad (.all (.ex H6.r.plan.schedule.batch.cover)) :=
  Blank.cover read

#check TranslateSignedTerms.sound
#check Output.codeReads
#check MatrixQuantifiers.allHolds
#check MatrixQuantifiers.existsHolds
#check Output.matrixValue
#check Output.matrixInjective
#check TranslateNatural.guards
#check MatrixLeaves.common
#check Blank.implementationLower
#check H6.Pieces.implementationLower
#print axioms extend_iff_cover
end LTF.SUPPLY
