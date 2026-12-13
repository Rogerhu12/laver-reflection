import LTF.D.InternalTrial
import LTF.I.Endpoint

/-! Check the proved sentence at the two actual consumers. -/
namespace LTF.D

open Laver.Arith

example : LTF.I.Coordinates := coordinates
example : PA LTF.I.datum.supply := Internal.Supply.packTriple.mp coordinates
example : PA LTF.I.datum.supply := LTF.I.trials coordinates
example : PA LTF.I.datum.supply := LTF.I.Trial.toTriple LTF.I.datum rfl coordinates

#check (coordinates : LTF.I.Coordinates)
#check (LTF.I.trials coordinates : PA LTF.I.datum.supply)
#print axioms LTF.D.coordinates
#print axioms LTF.D.supplyTriple

end LTF.D
