import LTF.HUGE.Replace
import LTF.HUGE.Shift

/-! The comparison with choice is valid on all pure conclusions. The
subsequent removal of choice only applies to arithmetic translations. -/
namespace LTF.HUGE
open Laver.Arith (Form PA)
open LTF.A.Model hiding slot
open LaverReflection (slot)
open LTF.Transfer
open Rows

def E_to_H := ∀ (M : Type) [Ops M] [IsPA M], FromEmbedding M
def H_to_E := ∀ (M : Type) [Ops M] [IsPA M], FromMeasure M

/-- Substitute zero in the unused source-code slot and retain q. -/
private def keepConclusion : Laver.Arith.Sub 2 1 := Fin.cases (.var 0) (fun _ => .num 0)

def PureEquiv (P Q : Prf) : Form 0 :=
  .all ((Form.iff (prov P (slot 1) 2) (prov Q (slot 1) 2)).sub keepConclusion)

theorem pure_iff {M : Type} [Ops M] (P Q : Prf) :
    sat (M := M) Fin.elim0 (PureEquiv P Q) ↔
      ∀ q : M, Proves P (num 0) q ↔ Proves Q (num 0) q := by
  rw [PureEquiv, sat]
  apply forall_congr'
  intro q
  rw [sat_sub, sat_iff]
  have env : (fun i => val (ext q Fin.elim0) (keepConclusion i)) =
      ext q (ext (num 0) Fin.elim0) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun v => Fin.elim0 v) j
      rfl
  rw [env]
  exact iff_congr (sat_ex ..) (sat_ex ..)

theorem allPure (eh : E_to_H) (he : H_to_E) :
    PA (PureEquiv prfHuge prfPlus) := by
  apply completeness
  intro A _ _
  rw [pure_iff]
  intro q
  exact ⟨sameSentence decodes_H decodes_E (replaceHuge (eh A)) (num 0) q,
    sameSentence decodes_E decodes_H (replaceEmbedding (he A)) (num 0) q⟩

theorem arithmetic (eh : E_to_H) (he : H_to_E) (ch : ChoiceRemoval) :
    PA (EquivAr prfHuge LaverReflection.prfTE) :=
  comparePure (fun A _ _ => replaceHuge (eh A)) (fun A _ _ => replaceEmbedding (he A)) ch

theorem reflectionBound (eh : E_to_H) (he : H_to_E) (ch : ChoiceRemoval)
    (pure : PA (GROWTH.Bound LaverReflection.prfTE)) :
    PA (.iff LaverReflection.LT RFNHuge) ∧ PA (GROWTH.Bound prfHuge) :=
  ⟨reflectHuge (fun A _ _ => replaceHuge (eh A)) (fun A _ _ => replaceEmbedding (he A)) ch,
    growHuge (fun A _ _ => replaceHuge (eh A)) (fun A _ _ => replaceEmbedding (he A)) ch pure⟩

#print axioms allPure
#print axioms arithmetic
#print axioms reflectionBound
end LTF.HUGE
