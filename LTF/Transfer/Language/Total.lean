import LTF.Transfer.Language.Derive
import LTF.Transfer.Language.Unique
import LTF.GROWTH.Threshold

/-! The source test inspects only the formation rows. The conclusion
uses the full graph from EquivAr, including its separate alternative
for a compressed block. -/
namespace LTF.Transfer.Language
open LTF.A.Model hiding slot
open LTF.B.FromTape.Translate.Language
open LaverReflection (slot N each someF arr both eqn)
open Laver.Arith (Form PA)
open LTF.GROWTH (atPair atPair_iff)
variable {M : Type} [Ops M]

def graphPair : Form 2 := arGraph (slot 0) (slot 1) 2
def grammarPair : Form 2 := legal (slot 0) 2

def Total : Form 0 :=
  (each fun a => arr (atPair grammarPair a (N 0))
    (someF fun q => both (atPair graphPair a q)
      (each fun v => arr (atPair graphPair a v) (eqn q v)))) 0

theorem total_iff :
    sat (M := M) Fin.elim0 Total ↔
      ∀ p : M, WellForm p (num 0) → ∃ q, Graph p q ∧ ∀ v, Graph p v → q = v := by
  unfold Total each arr someF both
  simp only [sat,sat_ex,sat_and,atPair_iff]
  apply forall_congr'
  intro p
  exact imp_congr (legalAt p (num 0)) Iff.rfl

theorem translate [IsPA M] {p : M} (s : WellForm p (num 0)) :
    ∃ q, Graph p q ∧ ∀ v, Graph p v → q = v := by
  obtain ⟨q,a⟩ := s.translate
  exact ⟨q,direct a,fun _ b => LTF.B.FromTape.Translate.Language.unique a b⟩

theorem total : PA Total := by
  apply completeness
  intro M ops pa
  exact total_iff.mpr (fun _ h => translate h)

#print axioms total
end LTF.Transfer.Language
