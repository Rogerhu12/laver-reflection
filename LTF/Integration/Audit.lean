import LTF.Integration.Assembly
import LTF.Integration.Records
import LTF.Integration.Compare
import LTF.A.DirectBridge
import LTF.H.ReadTruth
import LTF.H.Substitution
import LTF.B.Classify
import LTF.I.Integration

#check LTF.C.Hilbert.Direct.assemble
#print axioms LTF.C.Hilbert.Direct.assemble
#check LTF.B.Integration.direct
#print axioms LTF.B.Integration.direct
#check LTF.B.Integration.generate
#print axioms LTF.B.Integration.generate
#check LTF.E.FGConsumer.Names.rawGraph
#print axioms LTF.E.FGConsumer.Names.rawGraph
#check LTF.I.Direct.first_return
#print axioms LTF.I.Direct.first_return
#check LTF.I.Direct.target_iff
#print axioms LTF.I.Direct.target_iff
#check LTF.C.Hilbert.Direct.withTail
#print axioms LTF.C.Hilbert.Direct.withTail
#check LTF.I.Input.upper
#print axioms LTF.I.Input.upper
#check LTF.I.Input.assembled
#print axioms LTF.I.Input.assembled
#check LTF.I.Histories.fromTests
#print axioms LTF.I.Histories.fromTests
#check LTF.B.Integration.fromPieces
#print axioms LTF.B.Integration.fromPieces
#check LTF.B.Integration.throughScan
#print axioms LTF.B.Integration.throughScan
#check LTF.I.Direct.target_iff LTF.H.formation
#check (LTF.B.classify : LTF.I.Lines.Classify)
#check LTF.I.Direct.target_iff LTF.H.formation LTF.H.substitution
#check LTF.F.Joint.Decode.finish (check := LTF.B.classify)
#check LTF.I.assembleAll (checks := LTF.B.classify)
#check (LTF.A.Direct.formation : LTF.I.Direct.Formation LTF.I.Direct.implementation LTF.I.Direct.independent)
#check (LTF.A.Direct.substitution : LTF.I.Direct.Substitution LTF.I.Direct.implementation LTF.I.Direct.independent)
#check LTF.A.Direct.target_iff_of_remaining LTF.H.formation LTF.H.substitution
#check LTF.A.Direct.target_iff_of_remaining LTF.H.formation LTF.H.substitution (ht := LTF.H.readTruth) (it := LTF.H.readTruthRev)

-- Pin the two outstanding conversions and the exact PA target after applying
-- all six available arguments. This checks the conditional comparison only.
section
open LTF.I.Direct
variable (hc : Recode independent implementation) (ic : Recode implementation independent)
#check (LTF.A.Direct.target_iff_of_remaining LTF.H.formation LTF.H.substitution
  hc LTF.H.readTruth ic LTF.H.readTruthRev :
  LTF.I.target ↔ Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN))
#print axioms LTF.A.Direct.target_iff_of_remaining
end
