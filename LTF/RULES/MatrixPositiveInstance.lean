import LTF.RULES.MatrixShortSource
import LTF.RULES.MatrixShortImmediate

/-! A positive universal is opened at a real assignment update.
The chosen body sign appears after its own depth payment, and the
remaining interval and the full common extension are retained. -/
namespace LTF.RULES.MatrixPositiveInstance
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize)
open Heredity (Rows)
open Syntax (peak)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K B v X i a n : M}
  {T : Table s t} {P : Slots T h M}
  {raw : M → M → M → Prop} {U : M → M → Prop}
  {p : Env.Finite P b} {C : Chain T h H l X}
  {E : Rows P raw} {A : Relative.Look P raw}
  {J : Scale C.series E A (S K)}
  {w z w' : StateAt C.series (Env.slots p d) K (peak d)}

variable (book : Book J U)
  (lines : Lines C.series (Env.edit p d)
    (atomAt C.series raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
  (two : le (num 2) (peak d))
include book lines hi two

theorem openAt
    (low : lt (quant i a) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (quant i a))
    (spare : Spare (peak d) a)
    (path : (Space C.series (Env.slots p d) K (peak d)).Step
      (add (depth a) n) w z)
    (yes : Positive B v (quant i a) w)
    (change : Update (Env.edit p d) i w w') :
    ∃ u last : StateAt C.series (Env.slots p d) K (peak d),
      Further (spanSize (S K)) w' u ∧
      (Space C.series (Env.slots p d) K (peak d)).Step n u last ∧
      Positive B v a u := by
  have room : le (add (spanSize (S K)) (peak d)) H :=
    le_trans (add_le_add_left
      (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _)))
      (spanSize (S K))) hi
  have positive : lt (num 0) (peak d) :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 2)) two
  have independent : Independent C.series p d K
      (spanSize (S K)) B v i (quant i a) :=
    fun small => twinShadow lines hi small
  have retained := (MatrixShortSource.keepAt hi low independent change).mp yes
  obtain ⟨z',path',_⟩ := change.lift path
  have choice := choose C (Env.liftFinite p d) lines (book.leaves p d)
    room (subLow low) spare
  obtain ⟨u,last,reach,remaining,bodyYes | bodyNo⟩ := choice n w' z' path'
  · exact ⟨u,last,reach,remaining,bodyYes⟩
  have outerYes := reach.carry room (lines _ low).1.1
    (MatrixCheckedRank.fits positive bound).1 retained
  have stay : Update (Env.edit p d) i u u :=
    ⟨⟨rfl,rfl,(Env.edit p d).refl i u.1.arg⟩,rfl⟩
  have outerNo := (lines.instanceAt u low (wideOf hi low)).mpr
    ⟨u,stay,bodyNo⟩
  exact (MatrixShortImmediate.noBoth lines hi two (book.leaves p d)
    u low bound outerYes outerNo).elim

/-- An existential positive sign supplies an actual update at the
same column, time and age; it requires no extra sign-completeness premise. -/
omit book two in
theorem witnessAt
    (low : lt (opposite (quant i (opposite a))) d) :
    Positive B v (opposite (quant i (opposite a))) w ↔
      ∃ u : StateAt C.series (Env.slots p d) K (peak d),
        Update (Env.edit p d) i w u ∧ Positive B v a u := by
  have outerLow := lt_trans (Height.negSmall _) low
  have innerLow := subLow outerLow
  have outer := lines.flipped w low (wideOf hi low)
  have quantified := lines.instanceAt w outerLow (wideOf hi outerLow)
  constructor
  · intro yes
    obtain ⟨u,change,no⟩ := quantified.mp (outer.1.mp yes)
    exact ⟨u,change,(lines.flipped u innerLow (wideOf hi innerLow)).2.mp no⟩
  · rintro ⟨u,change,yes⟩
    exact outer.1.mpr (quantified.mpr
      ⟨u,change,(lines.flipped u innerLow (wideOf hi innerLow)).2.mpr yes⟩)

#print axioms openAt
#print axioms witnessAt
end LTF.RULES.MatrixPositiveInstance
