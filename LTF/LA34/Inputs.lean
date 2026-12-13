import LTF.Endpoint.Fixed
import LTF.I.ReferenceInduction
import LTF.LA34.Universal
import LTF.LA34.DirectSyntax
import LTF.LA34.FixedSyntax

/-! Even in the spliced case I4 supplies a checked component for each
antecedent. Invert the checker before projecting away the certificate. -/
namespace LTF.LA34
open Laver.Arith LTF.A.Model
open LTF.I.References (Checked)

variable {M : Type} [Ops M] [IsPA M]

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Formation for all three lanes of the unchanged internal checker. -/
theorem checkedFormed {t c : M} (h : Checked t c) : Formed c := by
  let ρ := ext t (ext c Fin.elim0)
  change sat ρ (B.prfAt (.var 0) (.var 1)) at h
  rw [B.prfAt,B.HeadCheck.satUnion,B.HeadCheck.satUnion] at h
  rcases h with d|f|s
  · exact directFormedAt ρ (.var 0) (.var 1) d
  · exact fixedFormedAt ρ (.var 0) (.var 1) f
  · exact spliceFormedAt ρ (.var 0) (.var 1) s

#print axioms checkedFormed
end LTF.LA34
