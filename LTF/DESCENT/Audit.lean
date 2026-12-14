import LTF.DESCENT.Objects
import LTF.DESCENT.Fixed
import LTF.DESCENT.Schemes
import LTF.DESCENT.Context
import LTF.DESCENT.Frame
import LTF.DESCENT.Cut
import LTF.DESCENT.OneRow
import LTF.DESCENT.Negative
import LTF.TOP3.Leaf

open Laver.Arith LTF.H6.Pieces.ZF LTF.B.Raw.ZACode
open LTF.DESCENT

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
