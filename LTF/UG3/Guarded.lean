import LTF.UG3.OldTrace
import LTF.UG3.Bridge
import LTF.UG3.Columns

/-! The C2 guard occurs in both the recognition and the interpolation
    field. This deduction adds it under the original seven binders
    and retains the two graphs extracted from the same column. -/
namespace LTF.UG3.Corrected
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Descent (I R)
open Height (segments)
set_option maxRecDepth 8192

def data := conj Height.ordinalData traceData
def interpolation := all 1 (all 3 (imp Height.source (Height.block Height.names data)))
def localData := conj (conj Height.record recognize) interpolation

def dataAt (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule interpolationBody data := by
  have h : Seq [interpolationBody] interpolationBody := Seq.top
  exact (((Seq.mp.liftTree (retain unit units)).mp h).mp ((Seq.mp.liftTree agree).mp h)).intro.proof

private def liftData {a b : Formula} (d : Rule a b) :
    (vs : List Nat) → Rule (Height.block vs a) (Height.block vs b)
  | [] => d
  | i :: vs => Stage.liftEx i (liftData d vs)

def atRequest (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule request interpolation :=
  underAll 1 (underAll 3 (underImp Height.source (liftData (dataAt unit units) Height.names)))

def guardedAt (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule ticket (imp request localData) := by
  have s : Seq [request,ticket] ticket := Seq.top.weak
  exact (Seq.pair ((Seq.mp.liftTree presentations).mp s)
    ((Seq.mp.liftTree (atRequest unit units)).mp Seq.top)).intro.intro.proof

end LTF.UG3.Corrected
