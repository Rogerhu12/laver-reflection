import LTF.RULES.MatrixInfinityParts

/-! Pay the fixed infinity axiom on the original, short Matrix.
The initial choice spends 53 positions. The remaining 32 suffice
for one step, a successor choice of depth 27 and its four-step test.
Every extension preserves the old omega name. -/
namespace LTF.RULES.MatrixInfinity
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References LTF.B.HeadCheck
open Relative (Scale spanSize)
open Heredity (Graded)
open Syntax (peak)
open MatrixPairSyntax (member both)
open MatrixInfinitySyntax
open MatrixOldNames (AtOld)
open MatrixDeniedInstance (bothLow denyAt)
open Names (beta omega succTest basePoint nextPoint closure inductiveSet)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K B v X i j k r q o n a : M}
  {T : Table s t} {P : Slots T h M}
  {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {C : Chain T h H l X} {U : M → M → Prop}
  {J : Scale C.series (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S K)}
  {w z : StateAt C.series (Env.slots (Heredity.Expiry.finite g p) d) K (peak d)}

variable (book : Book J U)
  (lines : Lines C.series (Env.edit (Heredity.Expiry.finite g p) d)
    (atomAt C.series raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
  (eight : le (num 8) (peak d)) (pos : lt (num 1) h)
include book lines hi eight pos

theorem close
    (low : lt (closure i j k r) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (closure i j k r))
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (old : AtOld w i (omega M))
    (path : (Space C.series (Env.slots (Heredity.Expiry.finite g p) d) K (peak d)).Step
      (num 32) w z)
    (no : Negative B v (closure i j k r) w) : False := by
  have two : le (num 2) (peak d) := le_trans (le_of_lt (num_lt.mpr (by decide : 2 < 8))) eight
  have whole : lt (quant j (arrow (member j i) (nextPoint i j k r))) d := low
  have wholeBound : MatrixCheckedRank.CodeBound (peak d)
      (quant j (arrow (member j i) (nextPoint i j k r))) := bound
  obtain ⟨u,edit,fail⟩ := (lines.instanceAt w whole (wideOf hi whole)).mp no
  obtain ⟨yes,bad⟩ := (MatrixShortImmediate.indicated lines hi two u
    (subLow whole) (subLow wholeBound)).2.mp fail
  have old' := MatrixOldNames.edited old edit ij
  obtain ⟨a,link⟩ := Stack.link (zero_le _) u.2.property
  obtain ⟨n,alias⟩ := MatrixAliases.guarded book lines (argL (subLow whole)) link old' yes
  obtain ⟨t,rest,_⟩ := edit.lift path
  exact MatrixInfinityParts.advance book lines hi eight pos
    (argR (subLow whole)) (argR (subLow wholeBound)) ik jk jr kr old' link alias rest bad

theorem paid
    (low : lt (inductiveSet i j k r) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (inductiveSet i j k r))
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r) :
    RateCost C.series (Heredity.Expiry.finite g p) K (peak d) d B v
      (num 85) (inductiveSet i j k r) := by
  refine ⟨low,?_⟩
  intro w z path denied
  have two : le (num 2) (peak d) := le_trans (le_of_lt (num_lt.mpr (by decide : 2 < 8))) eight
  have four : le (num 4) (peak d) := le_trans (le_of_lt (num_lt.mpr (by decide : 4 < 8))) eight
  have five : le (num 5) (peak d) := le_trans (le_of_lt (num_lt.mpr (by decide : 5 < 8))) eight
  have room : le (add (spanSize (S K)) (peak d)) H :=
    le_trans (add_le_add_left
      (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) (spanSize (S K))) hi
  have prefixPositive : lt (num 0) (add (spanSize (S K)) (peak d)) :=
    lt_of_lt_of_le (zero_lt_succ _) (le_add_right ..)
  have ex : lt (existsC i (inner i j k r)) d := low
  have exBound : MatrixCheckedRank.CodeBound (peak d) (existsC i (inner i j k r)) := bound
  have innerLow := (exLow ex).2
  have innerBound := (exLow exBound).2
  have present : Names.Ok s (w.1.col (num 0)) (omega M) :=
    ⟨w.1.front.bound (zero_le _),Names.omegaDepth (lt_of_lt_of_le pos w.1.front.start)⟩
  obtain ⟨w',edit,old⟩ := MatrixOldNames.install w (exLow ex).1 present
  have interval : (Space C.series (Env.slots (Heredity.Expiry.finite g p) d)
      K (peak d)).Step (add (depth (inner i j k r)) (num 32)) w z := by
    rw [innerDepth,← num_add]
    exact path
  obtain ⟨u,t,reach,rest,no⟩ :=
    denyAt book lines hi two ex exBound (innerSpare five) interval denied edit
  have old' := MatrixSuccessorData.omegaCarried pos prefixPositive reach old
  obtain left | right := MatrixBooleanThree.bothNegative lines room innerLow
    (MatrixBooleanThree.raiseSmall innerSmall four) no
  · exact MatrixInfinityParts.base book lines hi eight pos (bothLow innerLow).1
      (bothLow innerBound).1 ij jr old' rest left
  exact close book lines hi eight pos (bothLow innerLow).2 (bothLow innerBound).2
    ij ik jk jr kr old' rest right

theorem fixed (low : lt (num LTF.B.ZAx.infinity.form.code) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (num LTF.B.ZAx.infinity.form.code)) :
    RateCost C.series (Heredity.Expiry.finite g p) K (peak d) d B v
      (stages d) (num LTF.B.ZAx.infinity.form.code) := by
  rw [MatrixInfinitySyntax.literal] at low bound ⊢
  have different {a b : Nat} (no : a ≠ b) : (num a : M) ≠ num b :=
    fun eq => no (num_inj.mp eq)
  exact rateWeaken (paid book lines hi eight pos low bound
    (different (by decide)) (different (by decide)) (different (by decide))
    (different (by decide)) (different (by decide))) (MatrixInfinitySyntax.costFits eight)

theorem origin (hit : Wire.Occurs d q (one 7 o))
    (checked : Checked (singleton q (one 7 o)) q)
    (run : Runs (LTF.B.Raw.ZACode.fixed .infinity) (pair o q) (num 1)) :
    RateCost C.series (Heredity.Expiry.finite g p) K (peak d) d B v (stages d) q := by
  have low := lt_of_lt_of_le (Wire.checkedLow checked) (belowHost hit)
  have bound := MatrixShortSource.occurrenceBound hit checked
  obtain ⟨rfl,rfl⟩ := ZF.literal .infinity run
  exact fixed book lines hi eight pos low bound

#print axioms close
#print axioms paid
#print axioms fixed
#print axioms origin
end LTF.RULES.MatrixInfinity
