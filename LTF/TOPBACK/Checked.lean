import LTF.TOPBACK.Complete
import LTF.DESCENT.Part
import LTF.DESCENT.InitialZF

/-! The upper target W is itself a possible domain of interpretation.
Lower separation, replacement and all critical instances then refer
to a single cut. All assignments in that interpretation are covered. -/
namespace LTF.TOPBACK
open LTF.A.Model
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.TOP3
variable {M X : Type} [Ops M]
open LTF.DESCENT (World Elementary)
open LTF.B.HeadCheck (Runs)
variable [IsPA M] {d m n q u : M} {w : World M X}

open LTF.I.References (Checked)
open LTF.DESCENT
open LTF.LA2.Checker (WF)
variable {h : X → X} {K V W e : X} {A : M → X → Prop}

namespace Front
variable (p : Front w d h K V W e A)
include p

theorem initialValid {Y : Type} {L : World M Y}
    (c : Initial L w) (ok : Checked d q) : L.Valid q :=
  p.sound c.lift (c.zf p.ambient) ok

variable (base : w.mem (w.read (num 1)) W)
  (access : Witnesses w (Subtype.val : w.Part W → X))
include base access

theorem validW (ok : Checked d q) : (w.part W base access).Valid q := by
  have tgt := p.targetTV.zone p.targetClosed p.powers
  exact p.initialValid (w.initial W base access p.targetClosed tgt.full) ok

theorem checkedAt (ok : Checked d q) {f : M} (old : ∀ k, w.mem (w.value f k) W) :
    w.holds (Repair.code q) f := by
  have id : Related w w (w.clip W) f f := fun k => (w.oldClip W (old k)).symm
  exact (w.truthAt W id).mp (p.validW base access ok f)

theorem checked (ok : Checked d q) : w.holds (Repair.code q) (num 0) := by
  apply p.checkedAt base access ok
  intro k
  rw [w.ofLookup (H6.Assignment.nilValue k)]
  exact base

theorem checkedFormula (ok : Checked d q) (wf : WF q) : w.holds q (num 0) := by
  have v := p.checked base access ok
  rwa [Repair.sameCode wf] at v

end Front

#print axioms Front.initialValid
#print axioms Front.validW
#print axioms Front.checked
#print axioms Front.checkedFormula
end LTF.TOPBACK
