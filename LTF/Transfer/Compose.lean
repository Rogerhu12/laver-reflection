import LTF.Transfer.Interface
import LTF.A.DirectBridge

/-! Pointwise arithmetic equivalence, with the two proof numbers quantified
separately and the arithmetic code and its set translation fixed. -/
namespace LTF.Transfer
open Laver.Arith (PA Form)
open LaverReflection (slot)
open LTF.A.Model hiding slot

variable {M : Type} [Ops M] {P Q R : Prf}

def Graph (a q : M) : Prop :=
  sat (ext q (ext a Fin.elim0)) (arGraph (slot 0) (slot 1) 2)

def Proves (P : Prf) (a q : M) : Prop :=
  ∃ d, sat (ext d (ext q (ext a Fin.elim0))) (P (slot 2) (slot 1) 3)

theorem equiv_iff (P Q : Prf) :
    sat (M := M) Fin.elim0 (EquivAr P Q) ↔
      ∀ a q : M, Graph a q → (Proves P a q ↔ Proves Q a q) := by
  simp only [EquivAr, LaverReflection.each, LaverReflection.arr, LaverReflection.iffF,
    prov, LaverReflection.someF, sat, sat_iff, sat_ex, Proves, Graph]

theorem chain :
    PA (.imp (EquivAr P Q) (.imp (EquivAr Q R) (EquivAr P R))) := by
  apply completeness
  intro A _ _
  rw [sat, sat, equiv_iff, equiv_iff, equiv_iff]
  intro pq qr a q h
  exact (pq a q h).trans (qr a q h)

theorem compose (pq : PA (EquivAr P Q)) (qr : PA (EquivAr Q R)) :
    PA (EquivAr P R) :=
  Laver.Arith.Proof.mp (Laver.Arith.Proof.mp (chain (P := P) (Q := Q) (R := R)) pq) qr

theorem reverse (pq : PA (EquivAr P Q)) : PA (EquivAr Q P) := by
  apply completeness
  intro A _ _
  rw [equiv_iff]
  intro a q h
  exact ((equiv_iff P Q).mp (sound pq Fin.elim0) a q h).symm

/-- The only arithmetic transfers needed to compare a candidate
theory to the independent pure embedding scheme. -/
theorem throughChoice (toPlus : PA (EquivAr P prfPlus))
    (removeChoice : PA (EquivAr prfPlus LaverReflection.prfTE)) :
    PA (EquivAr P LaverReflection.prfTE) :=
  compose toPlus removeChoice

#print axioms chain
#print axioms throughChoice
end LTF.Transfer
