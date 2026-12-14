import LTF.TRACE.Before
import LTF.UG1.AbsoluteMaps
import LTF.UG1.AbsoluteTuple
import LTF.UG1.RelQuantifier
import LTF.UG1.RelSupply
import LTF.C.TableClosure

/-! Fix the syntax of all four graph tests and both satisfaction
relations before obtaining the interpolation witnesses. -/
namespace LTF.TRACE
open LTF.C.Hilbert LTF.C.Hilbert.C2.Geometry

def ranks : UG3.Inward.RankInputs where
  pairs := UG1.Absolute.Local.pairs
  entries := UG1.Absolute.Local.entries
  mapsAbs := UG1.Absolute.Local.mapsAbs
  tupleIn := UG1.Absolute.tupleIn

def truth : UG3.G06.Inputs where
  realize := UG1.Rel.realize UG1.Rel.satisfaction
  supply := UG1.Rel.supply
  relativize := UG1.Rel.relativize
  compareTuples := UG1.Rel.compareTuples

def atCarrier : Rule Before.input Before.needed := interpolate ranks truth

def closure : Rule products onCarrier :=
  Before.closure (Before.early atCarrier agree)

def atColumn : Rule ticket Stage.localData :=
  localStep (Before.later atCarrier) (Before.laterAgree agree)

#check atCarrier
#check atColumn
#print axioms atCarrier
#print axioms closure
#print axioms atColumn
end LTF.TRACE
