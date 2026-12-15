import LTF.GROWTH.Small.Factor
import LTF.GROWTH.Small.Span

/-! The projected entries from two distinct certificates agree. This
is the uniqueness argument for a finite table, run inside the model. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
variable {s' c' : M} (D : Spec s' c')

theorem evSame (b : le r s) (d : le r s') (x y : M) :
    ev C r x y = ev D r x y := by
  let A := fun z => ∀ a, cut r a = z → ∀ j, ev C r a j = ev D r a j
  have df : Definable A := by unfold A; small_def
  refine descending (n := P r) df ?_ (le_of_lt (cutBound r x)) x rfl y
  intro z _ more a e j
  apply induction_on (P := fun i => ev C r a i = ev D r a i) j (by small_def)
  · rw [evZero,evZero]
  intro i ih
  rw [evStep C b,evStep D d,← ih]
  rcases evRise C b a i with h|h
  · rw [h,evUnit C b,evUnit D d]
  rw [e] at h
  exact more _ h (le_of_lt (evBound ..)) _ (evSmall C ..) _

theorem sameAction (b : le r s) (d : le r s')
    (h : lt (J C a i) r) : J D a i = J C a i := by
  let u := C.table.star a (P i)
  let v := D.table.star a (P i)
  have same : cut r u = cut r v := evSame C D b d _ _
  have low : lt (val2 r u) r := by
    apply Classical.byContradiction
    intro bad
    have q := (val2_spec b u).mpr ((val2_spec (le_refl r) u).mp (le_of_not_lt bad))
    exact not_lt_of_le q h
  have eq : val2 r v = val2 r u :=
    (cutValEquiv (le_refl r) v).symm.trans
      ((congrArg (val2 r) same.symm).trans (cutValEquiv (le_refl r) u))
  exact (valLift d (by rw [eq]; exact low : lt (val2 r v) r)).trans
    (eq.trans (valLift b low).symm)

#print axioms evSame
#print axioms sameAction
end LTF.GROWTH.Small
