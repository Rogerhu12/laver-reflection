import LTF.EXPORT.SharedSyntax
import LTF.EXPORT.LogicalLiterals

/-! The fixed source body uses the same parameter slot throughout.
The fresh standard name is independent of the internally varying numeral. -/
namespace LTF.EXPORT.Translation.FixedNames
open LTF.A.Model
open LTF.EXPORT.Logical

def source : LTF.B.Fm := LTF.B.sigmaHat.body
def shifted : LTF.B.Fm := source.subCA 0 Shared.parameter
def natural : LTF.B.Fm :=
  (LTF.B.X.natFm 0).subCA 0 Shared.parameter

theorem safe : source.safe 0 Shared.parameter = true := by decide

theorem literalShift : shifted = source.sub 0 Shared.parameter :=
  LTF.B.Fm.subCA_eq_sub safe

theorem sourceFresh : source.free Shared.parameter = false :=
  LTF.B.sigmaHat.closed Shared.parameter (by decide)

theorem shiftedFresh : shifted.free 0 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [shifted,LTF.B.Fm.subCA,LTF.B.Fm.free_rename] at h
  obtain ⟨i,free,changed⟩ := h
  by_cases hi : i = 0
  · subst i
    have impossible : Shared.parameter = 0 := by
      simpa only [LTF.B.Fm.setAt,if_pos rfl,id_eq,↓reduceIte] using changed
    exact (by decide : Shared.parameter ≠ 0) impossible
  · have unused : source.free i = false := LTF.B.sigmaHat.closed i hi
    rw [unused] at free
    contradiction

variable {M : Type} [Ops M] [IsPA M]

theorem replacement :
    Replaced (num source.code : M) (num 0) (num Shared.parameter) (num shifted.code) := by
  rw [literalShift]
  exact literalReplaced source 0 Shared.parameter safe

theorem sourceAbsent :
    Absent (num source.code : M) (num Shared.parameter) :=
  literalAbsentAt source Shared.parameter sourceFresh

theorem shiftedAbsent :
    Absent (num shifted.code : M) (num 0) :=
  literalAbsentAt shifted 0 shiftedFresh

theorem sourceSelf : Self (num source.code : M) := literalSelf source
theorem shiftedSelf : Self (num shifted.code : M) := literalSelf shifted

#check replacement
#check sourceAbsent
#check shiftedAbsent
#print axioms replacement
#print axioms sourceAbsent
#print axioms shiftedAbsent
end LTF.EXPORT.Translation.FixedNames
