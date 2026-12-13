import LTF.A.Matrix
import LTF.A.HoldsComplete

/-! The two existential witnesses from LT force the original bounded
matrix on all sufficiently large squares. Their order in the assignment
is the reverse of their quantifier order. -/
namespace LTF.H6.Special
open Laver.Arith (ltSentence sigma matrix)
open LTF.A.Model

theorem period {M : Type} [Ops M] [IsPA M]
    (ltH : sat (Fin.elim0 : Fin 0 → M) ltSentence) (k : M) :
    ∃ d x u v, (num A.sigmaBlock.code : M) = pair d x ∧ d = S (S (num 0)) ∧
      Cutoff.Large (Cutoff.Force x (pair v (pair u (pair k (num 0)))) True) := by
  rw [ltSentence,sat] at ltH
  have body := ltH k
  rw [sigma,sat_ex] at body
  obtain ⟨u,hu⟩ := body
  obtain ⟨v,hv⟩ := (sat_ex ..).mp hu
  let e := ext v (ext u (ext k (Fin.elim0 : Fin 0 → M)))
  have good : bv e (A.encodeBd matrix) := (bv_encodeBd e matrix).mpr hv
  have forced := Cutoff.eventually e (A.encodeBd matrix)
  rw [show bv e (A.encodeBd matrix) = True from propext (iff_true_intro good)] at forced
  refine ⟨num 2,num (A.encodeBd matrix).code,u,v,?_,?_,forced⟩
  · exact num_pair 2 (A.encodeBd matrix).code
  · rw [numeral 1,numeral 0]

#print axioms period
end LTF.H6.Special
