import LTF.RULES.MatrixDeniedInstance
import LTF.RULES.MatrixSuccessorBody

/-! The zero and successor choices for infinity. The same omega name
is preserved throughout. A member supplies its current representative
and the first step makes room for its successor. -/
namespace LTF.RULES.MatrixInfinityParts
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
open MatrixDeniedInstance (exLow bothLow denyAt)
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

theorem base
    (low : lt (basePoint i j r) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (basePoint i j r))
    (ij : i ≠ j) (jr : j ≠ r)
    (old : AtOld w i (omega M))
    (path : (Space C.series (Env.slots (Heredity.Expiry.finite g p) d) K (peak d)).Step
      (num 32) w z)
    (bad : Negative B v (basePoint i j r) w) : False := by
  have two : le (num 2) (peak d) := le_trans (le_of_lt (num_lt.mpr (by decide : 2 < 8))) eight
  have three : le (num 3) (peak d) := le_trans (le_of_lt (num_lt.mpr (by decide : 3 < 8))) eight
  have positive := lt_trans zero_lt_one pos
  have room : le (add (spanSize (S K)) (peak d)) H :=
    le_trans (add_le_add_left
      (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) (spanSize (S K))) hi
  have prefixPositive : lt (num 0) (add (spanSize (S K)) (peak d)) :=
    lt_of_lt_of_le (zero_lt_succ _) (le_add_right ..)
  have ex : lt (existsC j (baseInner i j r)) d := low
  have innerLow := (exLow ex).2
  obtain ⟨w',edit,zero⟩ := MatrixOldZero.install positive w (exLow ex).1
  have interval : (Space C.series (Env.slots (Heredity.Expiry.finite g p) d)
      K (peak d)).Step (add (depth (baseInner i j r)) (num 23)) w z := by
    rw [baseDepth,← num_add]
    exact path
  obtain ⟨u,t,reach,_,no⟩ := denyAt book lines hi two ex bound
    (baseSpare three) interval bad edit
  have old' := MatrixSuccessorData.omegaCarried pos prefixPositive reach
    (MatrixOldNames.edited old edit ij)
  have zero' := MatrixOldZero.carried positive prefixPositive reach zero
  obtain left | right := MatrixBooleanThree.bothNegative lines room innerLow
    (MatrixBooleanThree.raiseSmall baseSmall two) no
  · have zeroLow : lt (quant r (opposite (member r j))) d := (bothLow innerLow).1
    obtain ⟨v',edit',no'⟩ := (lines.instanceAt u zeroLow (wideOf hi zeroLow)).mp left
    have atomLow : lt (member r j) d := lt_trans (Height.negSmall _) (subLow zeroLow)
    exact MatrixOldZero.noMember book lines atomLow (MatrixOldZero.edited zero' edit' jr)
      ((lines.flipped v' (subLow zeroLow) (wideOf hi (subLow zeroLow))).2.mp no')
  have atomLow : lt (member j i) d := (bothLow innerLow).2
  have atomBound : MatrixCheckedRank.CodeBound (peak d) (member j i) :=
    (bothLow (exLow (a := baseInner i j r) (i := j) bound).2).2
  exact MatrixShortImmediate.noBoth lines hi two (book.leaves (Heredity.Expiry.finite g p) d)
    u atomLow atomBound (MatrixSuccessorData.memberOmega book lines atomLow zero' old') right

theorem advance
    (low : lt (nextPoint i j k r) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (nextPoint i j k r))
    (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (old : AtOld w i (omega M)) (link : Index w a) (alias : MatrixAliases.Alias J w a j n)
    (path : (Space C.series (Env.slots (Heredity.Expiry.finite g p) d) K (peak d)).Step
      (num 32) w z)
    (bad : Negative B v (nextPoint i j k r) w) : False := by
  have two : le (num 2) (peak d) := le_trans (le_of_lt (num_lt.mpr (by decide : 2 < 8))) eight
  have three : le (num 3) (peak d) := le_trans (le_of_lt (num_lt.mpr (by decide : 3 < 8))) eight
  have positive := lt_trans zero_lt_one pos
  have room : le (add (spanSize (S K)) (peak d)) H :=
    le_trans (add_le_add_left
      (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) (spanSize (S K))) hi
  have prefixPositive : lt (num 0) (add (spanSize (S K)) (peak d)) :=
    lt_of_lt_of_le (zero_lt_succ _) (le_add_right ..)
  have ex : lt (existsC k (nextInner i j k r)) d := low
  have innerLow := (exLow ex).2
  have interval : (Space C.series (Env.slots (Heredity.Expiry.finite g p) d)
      K (peak d)).Step (add (num 1) (add (depth (nextInner i j k r)) (num 4))) w z := by
    rw [nextDepth,← num_add,← num_add]
    exact path
  obtain ⟨mid,first,last⟩ := (Space C.series
    (Env.slots (Heredity.Expiry.finite g p) d) K (peak d)).split interval
  have one : le (S (num 0)) (peak d) := by
    rw [← numeral 0]
    exact le_trans (le_of_lt (num_lt.mpr (by decide : 1 < 2))) two
  have denied := (Further.step room first).carry room (lines _ ex).2.1
    (MatrixCheckedRank.fits (lt_of_lt_of_le (zero_lt_succ _) one) bound).2 bad
  have first' : (Space C.series (Env.slots (Heredity.Expiry.finite g p) d) K (peak d)).Step
      (S (num 0)) w mid := by rw [← numeral 0]; exact first
  have ahead := MatrixSuccessorData.after link alias first'
  obtain ⟨x,_,name,_⟩ := alias
  obtain ⟨w',edit,succ⟩ := MatrixSuccessorData.installNext name first (exLow ex).1
  obtain ⟨u,t,reach,rest,no⟩ := denyAt book lines hi two ex bound
    (nextSpare three) last denied edit
  have old' := MatrixSuccessorData.omegaCarried pos prefixPositive reach
    (MatrixOldNames.edited (MatrixOldNames.later old first) edit ik)
  have succ' := MatrixOldNames.numberCarried positive prefixPositive reach succ
  have ahead' := (ahead.edited edit jk).carried positive reach
  obtain left | right := MatrixBooleanThree.bothNegative lines room innerLow
    (MatrixBooleanThree.raiseSmall nextSmall two) no
  · have sub : lt (quant r (succTest j k r)) d := (bothLow innerLow).1
    obtain ⟨v',edit',no'⟩ := (lines.instanceAt u sub (wideOf hi sub)).mp left
    obtain ⟨t',tail,_⟩ := edit'.lift rest
    exact MatrixSuccessorBody.close book lines room positive one (subLow sub)
      (ahead'.edited edit' jr) (MatrixOldNames.edited succ' edit' kr) tail no'
  have atomLow : lt (member k i) d := (bothLow innerLow).2
  have atomBound : MatrixCheckedRank.CodeBound (peak d) (member k i) :=
    (bothLow (exLow (a := nextInner i j k r) (i := k) bound).2).2
  exact MatrixShortImmediate.noBoth lines hi two (book.leaves (Heredity.Expiry.finite g p) d)
    u atomLow atomBound (MatrixSuccessorData.memberOmega book lines atomLow succ' old') right

#print axioms base
#print axioms advance
end LTF.RULES.MatrixInfinityParts
