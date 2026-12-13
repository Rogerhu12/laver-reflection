import LTF.UP1.Synchronize
import LTF.UP1.Identity
import LTF.UP1.Halving
import LTF.UP1.ShrinkSync
import LTF.UP1.Exponent
import LTF.UP1.Bound
import LTF.U1.Assembly

/-! One shared synchronization theorem feeds the half-image construction
and the comparison for a surviving right power. -/
namespace LTF.UP1
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic

def half : Rule counted halves := Halving.fromBare Traversal.synchronize

def shrink : Rule families shorter := Shrink.fromSync Traversal.synchronize

def periodInputs : OrbitInputs where
  first := UP1.first
  row := UP1.row
  identity := UP1.identity
  half := UP1.half
  classify := UP1.classify
  rowImage := UP1.rowImage
  shrink := UP1.shrink
  exponent := UP1.exponent
  bound := UP1.bound

def upper (geo : Geometry.Inputs) (digits : CodeInputs) : B.UpperInput :=
  U1.upper geo periodInputs digits

end LTF.UP1
