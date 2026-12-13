import LTF.LA34.Rows

namespace LTF.LA34
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (cellBelow number_below truthTag reading visit tests parameters sat_read)
open LTF.D.Internal.Supply (hide)
open LTF.F.Internal (skip)
open Coordinates (digitAt visitTestAt orbitAt)

set_option maxRecDepth 4096
set_option maxHeartbeats 460000
variable {M : Type} [Ops M]

variable [IsPA M]

/-- The G visit checks the descriptor, time and trial. The query label
in slot 16 after the fifteen witnesses is unused. -/
theorem visitBot (ρ : Fin 8 → M) (z k x y t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) visit) :
    sat (ext t (ext (bot M) (ext x (ext k (ext z ρ))))) visit := by
  suffices eq : sat (ext t (ext y (ext x (ext k (ext z ρ))))) visit ↔
      sat (ext t (ext (bot M) (ext x (ext k (ext z ρ))))) visit from eq.mp h
  simp only [visit, hide, sat_ex, tests, parameters, List.foldr, sat_and,
    sat_read,digitAt,visitTestAt,sat,val_lift]
  <;> rfl

end LTF.LA34
