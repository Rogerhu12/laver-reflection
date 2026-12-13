import LTF.UD1.PowerFactor
import LTF.UD1.PickDigit
import LTF.UD1.MulDistrib
import LTF.UD1.MulAssoc
import LTF.UD1.Quotient
import LTF.UD1.Earlier
import LTF.UD1.AddressBound

/-! D08. All addresses share one code. Growth is proved for each
prefix, then applied to the product of the two original dimensions. -/
namespace LTF.UD1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)

def carry : Rule laws (imp Earlier.before Earlier.factored) :=
  PowerFactor.derive (MulAssoc.expand MulDistrib.expand)

def preserve : Rule Growth.progress Append.earlier :=
  Earlier.derive carry (Quotient.finish MulDistrib.expand)

def digits : Rule arithmetic (ex 2 packed) :=
  Append.digits Address.bounded (Growth.growth (Growth.select Address.injective) preserve)

#print axioms carry
#print axioms preserve
#print axioms digits
end LTF.UD1
