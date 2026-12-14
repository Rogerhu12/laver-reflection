import LTF.TOP3.NameNumber
import LTF.B.Translate

/-! At the argument slot 3 the arithmetic compiler renames the
outer set binder to 8. At every other slot the two closed parts
of the body are unchanged by ordinary safe substitution. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.B (Fm)
variable {M : Type} [Ops M] [IsPA M]

private def initialPart (v : Nat) := Fm.all 4 (.imp (B.emptyAt 4) (.mem 4 v))

private def successorPart (v : Nat) :=
  Fm.all 4 (.imp (.mem 4 v) (.all 5 (.imp (B.succAt 4 5) (.mem 5 v))))

private def patternAt (i v : Nat) :=
  Fm.all v (.imp (initialPart v) (.imp (successorPart v) (.mem i v)))

private theorem captured : (patternAt 0 3).subCA 0 3 = patternAt 3 8 := by decide

private theorem unchangedParts (i : Nat) (h : i ≠ 3) :
    (patternAt 0 3).subCA 0 i = patternAt i 3 := by
  have a : (initialPart 3).free 0 = false := by decide
  have b : (successorPart 3).free 0 = false := by decide
  have safe : (patternAt 0 3).safe 0 i = true := by
    simp only [patternAt,Fm.safe,bne_iff_ne.mpr (Ne.symm h),
      Fm.safe_not_free a i,Fm.safe_not_free b i] <;> rfl
  rw [Fm.subCA_eq_sub safe]
  simp only [patternAt,Fm.sub,Fm.sub_not_free a i,Fm.sub_not_free b i] <;> rfl

private def openPattern (i v j k r : Nat) : Fm :=
  let zero := Fm.all r (.neg (.mem r j))
  let succ := Fm.all r (B.ZFHelpers.iffF (.mem r k)
    (B.ZFHelpers.orF (.mem r j) (.eq r j)))
  let base := Fm.all j (.imp zero (.mem j v))
  let step := Fm.all j (.imp (.mem j v) (.all k (.imp succ (.mem k v))))
  .all v (.imp base (.imp step (.mem i v)))

private theorem openPatternCode (i v j k r : Nat) :
    (num (openPattern i v j k r).code : M) = quant (num v)
      (naturalBody (num i) (num v) (num j) (num k) (num r)) := by
  simp only [openPattern,B.ZFHelpers.iffF,B.ZFHelpers.andF,B.ZFHelpers.orF,
    B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl

private theorem patternCode (i v : Nat) :
    (num (patternAt i v).code : M) = quant (num v)
      (naturalBody (num i) (num v) (num 4) (num 5) (num 7)) := by
  have e : patternAt i v = openPattern i v 4 5 7 := rfl
  rw [e,openPatternCode]

def setSlot (i : Nat) : Nat := if i = 3 then 8 else 3

theorem setSlot_ne (i : Nat) : i ≠ setSlot i ∧ setSlot i ≠ 4 ∧ setSlot i ≠ 5 := by
  unfold setSlot
  split <;> omega

theorem naturalCodeAt {m : Nat} (i : Fin m) :
    (num (B.ArithGraph.natural i).body.code : M) = quant (num (setSlot i.val))
      (naturalBody (num i.val) (num (setSlot i.val)) (num 4) (num 5) (num 7)) := by
  have e : (B.ArithGraph.natural i).body = patternAt i.val (setSlot i.val) := by
    change (patternAt 0 3).subCA 0 i.val = _
    by_cases h : i.val = 3
    · rw [h]
      exact captured
    · rw [setSlot,if_neg h]
      exact unchangedParts _ h
  rw [e,patternCode]

#print axioms naturalCodeAt
end LTF.TOP3.Command.Names
