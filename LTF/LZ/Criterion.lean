import LTF.LZ.Frame
import LTF.LZ.Open
import LTF.LZ.Literal

/-! Characterization at the exact H5 consumer. For the three negative
signs the necessary and sufficient condition is that the corresponding
literal cannot occur in the checked, active suffix context. -/
namespace LTF.LZ
open Laver.Arith
open LTF.A.Model
open LTF.L1.ZFStep
open LTF.Endpoint (r)
open LTF.I.Lines
open LTF.F.Internal (skip)
open LTF.B.Raw.ZACode

set_option maxRecDepth 4096

/-- No new condition is imposed on the tape. This predicate tests for
the indicated actual pair of codes under the original frame. -/
def occurrence (z : B.ZAx) : Form 8 := .ex (.and src (literal z))

def absent (z : B.ZAx) : Prop := Proof (frame r) (.neg (occurrence z))

theorem signObstruction (z : B.ZAx) (h : flag z.form = false) :
    LiteralCase r z ↔ absent z :=
  against (Γ := frame r) (t := src) (l := literal z)
    (y := (skip r.truth).lift) (literalNo z h)

theorem forbidden (h : r.ZF) (z : B.ZAx) (bad : flag z.form = false) : absent z :=
  (signObstruction z bad).mp (carry src (literal z) (current h))

/-- Both directions use the same checked frame. In particular no
unrestricted semantic failure is taken to refute a contextual proof. -/
theorem exactCriterion :
    r.ZF ↔ absent .ext ∧ absent .power ∧ absent .infinity := by
  constructor
  · intro h
    exact ⟨forbidden h .ext rfl,forbidden h .power rfl,forbidden h .infinity rfl⟩
  · rintro ⟨he,hp,hi⟩
    exact L1.ZFStep.zf r {
      scan := scan r
      horn := horn r
      extensional := (signObstruction .ext rfl).mpr he
      emptySet := emptySet
      pairing := pairing
      unionSet := unionSet
      powers := (signObstruction .power rfl).mpr hp
      infinity := (signObstruction .infinity rfl).mpr hi
      foundation := foundation
      separation := separation
      closeSep := closeSep
      replacement := replacement
      closeRepl := closeRepl }


#print axioms exactCriterion
end LTF.LZ
