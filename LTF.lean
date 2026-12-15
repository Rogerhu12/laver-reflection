import LT
import LTF.TOPQUOT.Proof
import LTF.Transfer.Applications

/-! Public entry point for both PA derivations. The external solution
exports TOPQUOT.proof under the name fixed by the challenge. -/

#check (LTF.TOPQUOT.proof :
  Laver.Arith.PA (Laver.Arith.Form.iff LaverReflection.LT LaverReflection.RFN))
#check (LTF.Transfer.checked :
  Laver.Arith.PA (LTF.Transfer.Statement.goal LTF.GROWTH.Machine.verifier))
#check (LTF.Transfer.fromInputs : Laver.Arith.PA LTF.Transfer.applications)
