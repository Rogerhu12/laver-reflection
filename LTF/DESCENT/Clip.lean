import LTF.DESCENT.InitialZF

/-! Restrict the upper naming to the actual elements of the cut.
The same default label is used for missing entries on both sides. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
variable {M Y : Type} [Ops M] [IsPA M] (U : World M Y) (b : Y)

abbrev Part := {x : Y // U.mem x b}

noncomputable def clip (x : Y) := by
  classical
  exact if U.mem x b then x else U.read (num 1)

theorem oldClip {x : Y} (h : U.mem x b) : U.clip b x = x := by
  simp [clip,h]

theorem clipDef : Definable₂ (fun u v => U.read v = U.clip b (U.read u)) := by
  have f (u v : M) : U.read v = U.clip b (U.read u) ↔
      (U.mem (U.read u) (U.read (U.quote b)) ∧ U.read v = U.read u) ∨
      (¬ U.mem (U.read u) (U.read (U.quote b)) ∧ U.read v = U.read (num 1)) := by
    by_cases h : U.mem (U.read u) b <;> simp [clip,U.read_quote,h]
  simp only [Definable₂,f]
  apply dp_or
  · apply dp_and
    · apply app₂ U.memDef (dt_var _) (dt_const _)
    apply app₂ U.equality <;> apply dt_var
  apply dp_and
  · apply dp_not
    apply app₂ U.memDef (dt_var _) (dt_const _)
  apply app₂ U.equality (dt_var _) (dt_const _)

variable (base : U.mem (U.read (num 1)) b)

theorem clipMap (base : U.mem (U.read (num 1)) b) : LabelMap U U (U.clip b) :=
  ⟨U.clipDef b,(U.oldClip b base).symm⟩

include base in
theorem inPart (x : Y) : U.mem (U.clip b x) b := by
  by_cases h : U.mem x b
  · rwa [U.oldClip b h]
  simpa [clip,h] using base

noncomputable def partNames (base : U.mem (U.read (num 1)) b) : Naming M (U.Part b) where
  read u := ⟨_,U.inPart b base (U.read u)⟩
  quote x := U.quote x.val
  read_quote := by
    intro x
    apply Subtype.ext
    change U.clip b (U.read (U.quote x.val)) = x.val
    rw [U.read_quote,U.oldClip b x.property]
  equality := by
    have f (u v : M) : U.clip b (U.read u) = U.clip b (U.read v) ↔
        ∃ z, U.read z = U.clip b (U.read u) ∧ U.read z = U.clip b (U.read v) := by
      constructor
      · exact fun h => ⟨_,U.read_quote _,(U.read_quote _).trans h⟩
      exact fun ⟨_,p,q⟩ => p.symm.trans q
    simp only [Definable₂,Subtype.mk.injEq,f]
    apply dp_ex
    apply dp_and <;> apply app₂ (U.clipDef b) <;> apply dt_var

theorem valueIn (base : U.mem (U.read (num 1)) b) (e i : M) :
    ((U.partNames b base).value e i).val = U.clip b (U.value e i) := rfl

end LTF.DESCENT.World
