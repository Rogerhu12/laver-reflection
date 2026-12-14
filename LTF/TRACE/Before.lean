import LTF.UG3.Interpolate
import LTF.C.BeforeClosure

/-! Interpolation and agreement are established on the carrier and its
coordinate relation, before the multiplication table is known to close. -/
namespace LTF.TRACE
open LTF.C.Hilbert LTF.C.Hilbert.C2.Geometry

def interpolate (u : UG3.Inward.RankInputs) (v : UG3.G06.Inputs) :
    Rule Before.input Before.needed :=
  UG3.beforeProducts u v

def agree : Rule Before.body Height.compatible :=
  UG3.agreeBefore

def interpolation (u : UG3.Inward.RankInputs) (v : UG3.G06.Inputs) :
    Rule Before.input Height.interpolation :=
  Before.early (interpolate u v) agree

#check interpolate
#print axioms interpolate
#check agree
#print axioms agree
#print axioms interpolation
end LTF.TRACE
