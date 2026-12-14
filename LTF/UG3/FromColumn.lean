import LTF.UG3.SmallGraph
import LTF.UG3.RightHeight
import LTF.UG3.Need

/-! The names 107 and 108 of the right map are local to this
    deduction. They are hidden before the original left map is used.
    The segment is not hidden, so the lift still acts on that segment. -/
namespace LTF.UG3.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Interpolation (condition opened)
set_option maxRecDepth 8192

def restrictedTests := all 106 (all 107 (all 108 (imp (valid 108 106)
  (conj rankImages restrictionTruth))))

def initialGraph : Rule layered (imp condition (imp restrictedTests (imp view (existsIn 91)))) := by
  let Γ := [view,restrictedTests,condition,layered]
  have l : Seq Γ layered := Seq.top.weak.weak.weak
  have c : Seq Γ condition := Seq.top.weak.weak
  have h : Seq Γ view := Seq.top
  have t : Seq Γ restrictedTests := Seq.top.weak
  have b := (((Seq.mp.liftTree boundExists).mp l).mp h.first).mp c.first
  have k := (((Seq.mp.liftTree outerGraph).mp l).mp h.first).mp c.first
  have z := t.spec.spec.spec.mp h.first
  have m := (((((Seq.mp.liftTree fromRestrictions).mp l).mp h.first).mp c).mp z.first).mp z.second
  have u := (((Seq.mp.liftTree withComparisons).mp l).mp c).mp h
  exact (((u.mp b).mp k).mp m).intro.intro.intro.intro.proof

private def hideMap : Rule layered (imp condition (imp restrictedTests
    (imp representatives (existsIn 91)))) := by
  have x : Seq [view,restrictedTests,condition,layered] (existsIn 91) := ⟨initialGraph⟩
  exact (Height.unpack [106,107,108] x (by decide +kernel)).intro.intro.intro.intro.proof

def inLarger : Rule opened (imp condition (imp restrictedTests (existsIn 91))) := by
  let Γ := [restrictedTests,condition,opened]
  have c : Seq Γ condition := Seq.top.weak
  have o : Seq Γ opened := Seq.top.weak.weak
  have l := ((Seq.mp.liftTree ticketCarrier).mp o.first).first.first.first.first
  have v := ((Seq.mp.liftTree source).mp o).mp c
  exact (((((Seq.mp.liftTree hideMap).mp l).mp c).mp Seq.top).mp v).intro.intro.intro.proof

end LTF.UG3.Small
