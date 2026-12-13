/- Adapted for the G14 column construction from LTF/UG3/MemberBridge.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Canonical
import LTF.UG2.Column.Pool
import LTF.C.MemberTest

namespace LTF.UG2.Column.MapCells
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D)
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

/-- Membership on the actual comparison map of a pool representative.
    First move the three free parameters to their independent names,
    then change bound-variable names by Hilbert deductions. -/
def actual := OpenB.read (B.EmbeddingFormula.elementary (108 : Fin 120) 30 107)
def renamed := ((OpenB.elementary.change 5 108).change 4 107).change 3 D

def lower : Rule actual renamed := Canonical.verified actual renamed
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def moveMap : Rule (OpenB.elementary.change 5 108)
    (CriticalMove.members.change 5 108) := by
  have d : Seq [] (all 5 (imp OpenB.elementary CriticalMove.members)) :=
    ⟨.generalize 5 MemberTest.members⟩
  exact (d.inst 108 (by decide +kernel)).proof

private def moveTarget : Rule ((OpenB.elementary.change 5 108).change 4 107)
    (CriticalMove.members.change 5 108) := by
  have d : Seq [] (all 4 (imp (OpenB.elementary.change 5 108)
      (CriticalMove.members.change 5 108))) := ⟨.generalize 4 moveMap⟩
  exact (d.inst 107 (by decide +kernel)).proof

private def moveSource : Rule renamed (CriticalMove.members.change 5 108) := by
  have d : Seq [] (all 3 (imp ((OpenB.elementary.change 5 108).change 4 107)
      (CriticalMove.members.change 5 108))) := ⟨.generalize 3 moveTarget⟩
  exact (d.inst D (by decide +kernel)).proof

def actualMembers : Rule actual (CriticalMove.members.change 5 108) :=
  cut lower moveSource

end LTF.UG2.Column.MapCells
