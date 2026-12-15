import LTF.RULES.MatrixPositiveInstance
import LTF.RULES.MatrixInfinitySyntax

/-! Open a negative existential at any actual witness. Choose the
body directly, so no extra rank or cost for the inner negation is used.
The returned extension starts at the edited assignment. -/
namespace LTF.RULES.MatrixDeniedInstance
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize)
open Heredity (Rows)
open Syntax (peak)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K B v X i a n c : M}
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


omit book lines hi two in
theorem exLow (low : lt (existsC i a) c) : lt i c ∧ lt a c := by
  have top : lt (quant i (opposite a)) c := lt_trans (Height.negSmall _) low
  exact ⟨varLow top,lt_trans (Height.negSmall _) (subLow top)⟩

omit book lines hi two in
theorem bothLow (low : lt (MatrixPairSyntax.both a i) c) : lt a c ∧ lt i c := by
  have mid : lt (arrow a (opposite i)) c := lt_trans (Height.negSmall _) low
  exact ⟨argL mid,lt_trans (Height.negSmall _) (argR mid)⟩

theorem denyAt
    (low : lt (existsC i a) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (existsC i a))
    (spare : Spare (peak d) a)
    (path : (Space C.series (Env.slots p d) K (peak d)).Step
      (add (depth a) n) w z)
    (no : Negative B v (existsC i a) w)
    (change : Update (Env.edit p d) i w w') :
    ∃ u last : StateAt C.series (Env.slots p d) K (peak d),
      Further (spanSize (S K)) w' u ∧
      (Space C.series (Env.slots p d) K (peak d)).Step n u last ∧
      Negative B v a u := by
  have outer : lt (quant i (opposite a)) d := lt_trans (Height.negSmall _) low
  have outerBound : MatrixCheckedRank.CodeBound (peak d) (quant i (opposite a)) :=
    lt_trans (Height.negSmall _) bound
  have room : le (add (spanSize (S K)) (peak d)) H :=
    le_trans (add_le_add_left
      (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _)))
      (spanSize (S K))) hi
  have positive : lt (num 0) (peak d) :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 2)) two
  have yes := (lines.flipped w low (wideOf hi low)).2.mp no
  have independent : Independent C.series p d K
      (spanSize (S K)) B v i (quant i (opposite a)) :=
    fun small => twinShadow lines hi small
  have retained := (MatrixShortSource.keepAt hi outer independent change).mp yes
  obtain ⟨z',path',_⟩ := change.lift path
  have choice := choose C (Env.liftFinite p d) lines (book.leaves p d)
    room (exLow low).2 spare
  obtain ⟨u,last,reach,remaining,bodyYes | bodyNo⟩ := choice n w' z' path'
  · have outerYes := reach.carry room (lines _ outer).1.1
      (MatrixCheckedRank.fits positive outerBound).1 retained
    have stay : Update (Env.edit p d) i u u :=
      ⟨⟨rfl,rfl,(Env.edit p d).refl i u.1.arg⟩,rfl⟩
    have neg := (lines.flipped u (subLow outer) (wideOf hi (subLow outer))).2.mpr bodyYes
    have outerNo := (lines.instanceAt u outer (wideOf hi outer)).mpr ⟨u,stay,neg⟩
    exact (MatrixShortImmediate.noBoth lines hi two (book.leaves p d)
      u outer outerBound outerYes outerNo).elim
  exact ⟨u,last,reach,remaining,bodyNo⟩

#print axioms denyAt
end LTF.RULES.MatrixDeniedInstance
