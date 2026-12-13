import LTF.D.SupplyProof
import LTF.Integration.Readback
import LTF.I.Integration

/-! D2 at the consumers. The one closed data derivation supplies the
original triple, with the three independent slots of the fixed backend.
The finite interpretation and its other inputs remain separate. -/
namespace LTF.D

open Laver.Arith

theorem coordinateSupply : LTF.I.Coordinates := Internal.Supply.dataProof

theorem trials : PA LTF.I.datum.supply := LTF.I.trials coordinateSupply

theorem useLength (h : PA (LTF.F.Internal.Finite.statement LTF.I.datum)) :
    PA (.imp ltSentence (LTF.A.Outer.RFN LTF.I.fixedBackend)) :=
  LTF.F.Joint.Decode.useLength coordinateSupply h

#check (Internal.Supply.dataProof : PA Internal.Supply.dataSentence)
#check (Internal.Supply.packTriple.mp coordinateSupply : PA LTF.I.datum.supply)
#check (fun (item : Form 5) (test : Form 8) =>
  LTF.F.Joint.Decode.finish item test coordinateSupply)

#check (fun r q a c => LTF.I.assembleAll r q a c coordinateSupply)

#print axioms coordinateSupply
#print axioms trials
#print axioms useLength

end LTF.D
