import LTF.UG2.Certificate
import LTF.UG2.Relation
import LTF.UG2.LowerLevels
import LTF.C.MemberTest

/- G14. Adapted from integration/UG3 at 50af195, LTF/UG3/MemberBridge.lean. -/
namespace LTF.UG2.LowMap
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D)
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Membership on the actual comparison map of a pool representative.
    First move the three free parameters to their independent names,
    then change bound-variable names by Hilbert deductions. -/
def actual := OpenB.read (B.EmbeddingFormula.elementary (108 : Fin 120) 30 107)
def renamed := ((OpenB.elementary.change 5 108).change 4 107).change 3 D

def lower : Rule actual renamed := Alpha.sound 128 _ _ (by decide +kernel)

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

end LTF.UG2.LowMap
