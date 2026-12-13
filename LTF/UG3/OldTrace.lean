import LTF.UG3.Clean
import LTF.UG3.Fill

/-! The two occurrences of the old-trace premise must be identical. These
    definitions spell the edited formula in the syntax available on U1.
    They use the source stored in the interpolation body. -/
namespace LTF.UG3.Corrected
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (F T D B K pool V clean describes tests cell lookup)
open Descent (edge I R)

def oldTrace := conj (clean 3) (conj (mem F pool) (describes D 3 F))
def recognize := all 3 (all F (all T (imp oldTrace
  (imp (conj (clean T) (tests D (iff (cell T) lookup))) (edge R 3 T)))))
def traceData := conj oldTrace (conj (mem K pool)
  (conj (all 15 (imp (mem 15 D) (mem 15 V)))
  (conj (describes V B K) (conj Height.filled Height.compatible))))

def presentations : Rule ticket (conj Height.record recognize) :=
  both record cleanStep

def old : Rule interpolationBody oldTrace := by
  have h : Seq [interpolationBody] interpolationBody := Seq.top
  have s := ((Seq.mp.liftTree sourceGuard).mp h.first).spec.spec.mp h.second.first
  exact (Seq.pair s.first h.second.second.first).intro.proof

/-- Check the application in the corrected simultaneous step directly,
    leaving the chosen representative and all seven names untouched. -/
def simultaneous : Rule interpolationBody (imp Guard.result (edge R 3 T)) := by
  have h : Seq [interpolationBody] interpolationBody := Seq.top
  have t := ((Seq.mp.liftTree presentations).mp h.first).second
  exact (t.spec.spec.spec.mp ((Seq.mp.liftTree old).mp h)).intro.proof

/-- The implication is internal to ZF. It isolates the use of compatibility
    in the corrected trace, separately from constructing the seven witnesses. -/
def retain (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule interpolationBody (imp Height.compatible (conj Height.ordinalData traceData)) := by
  have h : Seq [interpolationBody] interpolationBody := Seq.top
  have s := (Seq.mp.liftTree old).mp h
  have f := (Seq.mp.liftTree (fill unit units)).mp h
  have r := h.second.second.second
  have k := r.second.first
  have t : Seq [Height.compatible,interpolationBody] traceData := Seq.pair s.weak
    (Seq.pair k.first.weak (Seq.pair k.second.first.weak
    (Seq.pair k.second.second.weak (Seq.pair f.weak Seq.top))))
  exact (Seq.pair r.first.weak t).intro.intro.proof

end LTF.UG3.Corrected
