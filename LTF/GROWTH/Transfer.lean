import LTF.GROWTH.Target
import LTF.HUGE.Assembly

namespace LTF.GROWTH
open Laver.Arith (PA)
open LaverReflection (T F slot prfTE)
open LTF.A.Model hiding slot
open LTF.Transfer
variable {M : Type} [Ops M] {P Q : Prf}

theorem consequence_iff (B : T → F) (P : Prf) :
    sat (M := M) Fin.elim0 (consequence B P) ↔
      (sat (M := M) Fin.elim0 LaverReflection.LT →
        ∀ s q : M, Graph s q → Proves P s q →
          sat (ext q (ext s Fin.elim0)) (B (slot 0) 2)) := by
  simp only [consequence, LaverReflection.each, LaverReflection.arr,
    prov, LaverReflection.someF, sat, sat_ex, Proves, Graph]

/-- Keep the body and its parameters fixed while changing the theory. -/
theorem transfer (B : T → F) :
    PA (.imp (EquivAr P Q) (.iff (consequence B P) (consequence B Q))) := by
  apply completeness
  intro A _ _
  rw [sat, sat_iff, equiv_iff, consequence_iff, consequence_iff]
  intro e
  constructor
  · exact fun h period s q g d => h period s q g ((e s q g).mpr d)
  · exact fun h period s q g d => h period s q g ((e s q g).mp d)

theorem pullback (e : PA (EquivAr P Q)) (h : PA (Bound Q)) : PA (Bound P) := by
  have v := Laver.Arith.Proof.mp (transfer (P := P) (Q := Q) witnesses) e
  apply completeness
  intro A _ _
  exact ((sat_iff ..).mp (sound (M := A) v Fin.elim0)).mpr (sound h Fin.elim0)

/-- This specializes the conditional arithmetic comparison. Its remaining
growth input is a genuine PA theorem over the original pure scheme. -/
theorem boundOf (measures : HUGE.Measures) (choice : HUGE.ChoiceRemoval)
    (pure : PA (Bound prfTE)) : PA (Bound HUGE.prfHuge) :=
  pullback (HUGE.arithmeticOf measures choice) pure

#check (boundOf : HUGE.Measures → HUGE.ChoiceRemoval → PA (Bound prfTE) →
  PA (Bound HUGE.prfHuge))
#print axioms transfer
#print axioms boundOf
end LTF.GROWTH
