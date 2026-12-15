import LTF.UG3.ActualAbsoluteness
import LTF.UG3.MoveProof
import LTF.UG3.Assemble
import LTF.UG3.LargerRank
import LTF.UG3.Guarded

/-! G24. Close the two tests at every actual cut under the original
quantifier prefix. In particular the height and piece read by the
last two entries are fixed before the graph is reflected. -/
namespace LTF.UG3
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Interpolation (opened condition reflected)
open Descent (I)
open Height (F)
open Narrow (fresh)
set_option maxRecDepth 16384

def Small.verifyAll (u : Inward.RankInputs) : Rule opened Small.reflectionChecks := by
  have h : Seq [condition,opened] opened := Seq.top.weak
  have a := ((Seq.mp.liftTree (Small.absolute u)).mp h).mp Seq.top
  have b := ((Seq.mp.liftTree Small.transported).mp h).mp Seq.top
  have z := Seq.gen Height.B (Seq.pair a b).intro (fresh (by decide +kernel))
  have v := Seq.gen Height.i z (fresh (by decide +kernel))
  have d := Seq.gen 118 v (fresh (by decide +kernel))
  have e := Seq.gen 117 d (fresh (by decide +kernel))
  exact (Seq.gen 116 e (fresh (by decide +kernel))).intro.proof

def reflectGraph (u : Inward.RankInputs) (v : G06.Inputs) :
    Rule opened reflected := by
  have h : Seq [opened] opened := Seq.top
  have k := (Seq.mp.liftTree (Small.verifyAll u)).mp h
  exact (((Seq.mp.liftTree (Small.forAllLayers v)).mp h).mp k).intro.proof

def beforeProducts (u : Inward.RankInputs) (v : G06.Inputs) :
    Rule C2.Geometry.Before.input C2.Geometry.Before.needed := by
  have h : Seq [beforeTicket] beforeTicket := Seq.top
  have d : Tree Interpolation.tests := .generalize 1 (.generalize 3 (.generalize F
    (.generalize 107 (.generalize 108 (.generalize 115 (reflectGraph u v))))))
  exact (((Seq.mp.liftTree Interpolation.afterTests).mp h).mp
    (Seq.mp.liftTree d)).intro.proof

/-- A table that is already closed can use the same witnesses. -/
def interpolate (u : Inward.RankInputs) (v : G06.Inputs)
    (_unit : Rule carrierData (Stage.elt I)) (_units : Rule ready Stage.units) :
    Rule ticket request :=
  C2.Geometry.Before.later (beforeProducts u v)

/-- The corrected C2 consumption does not project the obsolete dirty case. -/
def Corrected.localStep (u : Inward.RankInputs) (v : G06.Inputs)
    (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule ticket Corrected.localData := by
  have h : Seq [ticket] ticket := Seq.top
  have t := (Seq.mp.liftTree (UG3.interpolate u v unit units)).mp h
  exact (((Seq.mp.liftTree (Corrected.guardedAt unit units)).mp h).mp t).intro.proof

def Corrected.columns (u : Inward.RankInputs) (v : G06.Inputs)
    (unit : Rule carrierData (Stage.elt I)) (total : Rule ready Stage.total)
    (units : Rule ready Stage.units) : Rule ready (Stage.allColumns Corrected.localData) := by
  have s : Seq [conj (Stage.column 41) ticket] (conj (Stage.column 41) ticket) := Seq.top
  have d := (Seq.mp.liftTree (Corrected.localStep u v unit units)).mp s.second
  have k := (Seq.pair s.first d).intro.proof
  exact LTF.U1.cut (Columns.family total) (underAll 41 (underImp (Stage.elt 41)
    (Stage.liftEx Descent.R (Stage.liftEx Height.segments k))))

end LTF.UG3
