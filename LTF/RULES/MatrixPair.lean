import LTF.RULES.MatrixPairBody

/-! Pay the actual pairing origin on the same peak-carrier matrix.
The collected witness is installed after one original step; one common
extension chooses the inner universal, retaining that very witness.
Its negative alternative closes on the remaining original step. -/
namespace LTF.RULES.MatrixPair
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References LTF.B.HeadCheck
open Relative (Scale spanSize)
open Heredity (Graded)
open Syntax (peak)
open MatrixPairSyntax (member either both body inner witness formula cost)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K B v X i j k r q o : M}
  {T : Table s t} {P : Slots T h M}
  {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {C : Chain T h H l X} {U : M → M → Prop}
  {J : Scale C.series (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S K)}

variable (book : Book J U)
  (lines : Lines C.series (Env.edit (Heredity.Expiry.finite g p) d)
    (atomAt C.series raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
  (three : le (num 3) (peak d))
include book lines hi three

theorem witnessCost (low : lt (witness i j k r) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (witness i j k r))
    (leftVar : lt i d) (rightVar : lt j d)
    (ik : i ≠ k) (jk : j ≠ k) (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r) :
    RateCost C.series (Heredity.Expiry.finite g p) K (peak d) d B v
      (cost i j k r) (witness i j k r) := by
  refine ⟨low,?_⟩
  intro w z path bad
  have outerLow : lt (quant k (opposite (inner i j k r))) d :=
    lt_trans (Height.negSmall _) low
  have outerBound : MatrixCheckedRank.CodeBound (peak d)
      (quant k (opposite (inner i j k r))) := lt_trans (Height.negSmall _) bound
  have innerLow : lt (inner i j k r) d :=
    lt_trans (Height.negSmall _) (subLow outerLow)
  have room : le (add (spanSize (S K)) (peak d)) H :=
    le_trans (add_le_add_left
      (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) (spanSize (S K))) hi
  have peakPositive : lt (num 0) (peak d) :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 3)) three
  have one : le (S (num 0)) (peak d) := by
    rw [← numeral 0]
    exact le_trans (le_of_lt (num_lt.mpr (by decide : 1 < 3))) three
  have prefixPositive : lt (num 0) (add (spanSize (S K)) (peak d)) :=
    lt_of_lt_of_le (zero_lt_succ _) (le_add_right ..)
  have outerFits := MatrixCheckedRank.fits peakPositive outerBound
  have denied := (lines.flipped w low (wideOf hi low)).2.mp bad
  have valid : Env.Good (Heredity.Expiry.slots g p) d b
      (w.1.col (num 0)) w.1.arg := w.1.valid
  obtain ⟨x,atX⟩ := valid.get leftVar
  obtain ⟨z₀,atZ⟩ := valid.get rightVar
  obtain ⟨u,first,last⟩ := (Space C.series
    (Env.slots (Heredity.Expiry.finite g p) d) K (peak d)).split
      (n := num 1) (m := add (depth (inner i j k r)) (num 1)) path
  have forward := Point.forward first.1 zero_lt_one
  have endAt := lt_of_le_of_lt (succ_le_of_lt forward.sep) (forward.dst.bound (zero_le _))
  have twoH : le (num 2) H := by
    have two : le (num 2) (spanSize (S K)) := by
      rw [Relative.spanSucc,numeral 1,numeral 0]
      exact Wire.succMono (Wire.succMono (zero_le _))
    exact le_trans two (le_of_lt J.high)
  obtain ⟨y,rep⟩ := Heredity.Expiry.makeCouple (c := C) w.1 twoH endAt
    (valid.ok atX) (valid.ok atZ)
  obtain ⟨u₀,change,tracked⟩ := MatrixTracked.enter rep.1 first (varLow outerLow)
  have retained := (Further.step room first).carry room (lines _ outerLow).1.1 outerFits.1 denied
  have independent : Independent C.series (Heredity.Expiry.finite g p) d K
      (spanSize (S K)) B v k (quant k (opposite (inner i j k r))) :=
    fun low => twinShadow lines hi low
  have retained' := (MatrixShortSource.keepAt hi outerLow independent change).mp retained
  obtain ⟨z',path',_⟩ := change.lift last
  have choice := choose C (Env.liftFinite (Heredity.Expiry.finite g p) d)
    lines (book.leaves (Heredity.Expiry.finite g p) d) room innerLow
      (MatrixPairSyntax.innerSpare three)
  obtain ⟨v',t,reach,remaining,yes|no⟩ := choice (num 1) u₀ z' path'
  · have held := reach.carry room (lines _ outerLow).1.1 outerFits.1 retained'
    have innerNeg := (lines.flipped v' (subLow outerLow)
      (wideOf hi (subLow outerLow))).2.mpr yes
    have stay : Update (Env.edit (Heredity.Expiry.finite g p) d) k v' v' :=
      ⟨⟨rfl,rfl,(Env.edit (Heredity.Expiry.finite g p) d).refl k v'.1.arg⟩,rfl⟩
    exact lines.clash v' (book.leaves (Heredity.Expiry.finite g p) d) room outerLow outerFits held
      ((lines.instanceAt v' outerLow (wideOf hi outerLow)).mpr ⟨v',stay,innerNeg⟩)
  obtain ⟨u',changeArg,badBody⟩ := (lines.instanceAt v' innerLow (wideOf hi innerLow)).mp no
  have track := MatrixTracked.edited
    (MatrixTracked.carried rep.1 prefixPositive reach tracked) kr changeArg
  obtain ⟨t',tail,_⟩ := changeArg.lift remaining
  exact MatrixPairBody.close book lines room one (subLow innerLow) ik jk ir jr
    atX atZ rep track tail badBody

theorem paid (low : lt (formula i j k r) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (formula i j k r))
    (ik : i ≠ k) (jk : j ≠ k) (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r) :
    RateCost C.series (Heredity.Expiry.finite g p) K (peak d) d B v
      (stages d) (formula i j k r) := by
  have room : le (add (spanSize (S K)) (peak d)) H :=
    le_trans (add_le_add_left
      (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) (spanSize (S K))) hi
  have peakPositive : lt (num 0) (peak d) :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 3)) three
  have innerLow := subLow low
  have witnessLow := subLow innerLow
  have innerBound := subLow bound
  have witnessBound := subLow innerBound
  have base := rateWeaken
    (witnessCost book lines hi three witnessLow witnessBound (varLow low) (varLow innerLow)
      ik jk ir jr kr) (MatrixPairSyntax.costFits witnessLow)
  exact generalizeAt lines room low (MatrixCheckedRank.fits peakPositive bound)
    (generalizeAt lines room innerLow (MatrixCheckedRank.fits peakPositive innerBound) base)

theorem fixed (low : lt (num LTF.B.ZAx.pair.form.code) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (num LTF.B.ZAx.pair.form.code)) :
    RateCost C.series (Heredity.Expiry.finite g p) K (peak d) d B v
      (stages d) (num LTF.B.ZAx.pair.form.code) := by
  rw [MatrixPairSyntax.literal] at low bound ⊢
  have different {a b : Nat} (no : a ≠ b) : (num a : M) ≠ num b :=
    fun eq => no (num_inj.mp eq)
  exact paid book lines hi three low bound
    (different (by decide)) (different (by decide)) (different (by decide))
    (different (by decide)) (different (by decide))

theorem origin (hit : Wire.Occurs d q (one 7 o))
    (checked : Checked (singleton q (one 7 o)) q)
    (run : Runs (LTF.B.Raw.ZACode.fixed .pair) (pair o q) (num 1)) :
    RateCost C.series (Heredity.Expiry.finite g p) K (peak d) d B v (stages d) q := by
  have low := lt_of_lt_of_le (Wire.checkedLow checked) (belowHost hit)
  have bound := MatrixShortSource.occurrenceBound hit checked
  obtain ⟨rfl,rfl⟩ := ZF.literal .pair run
  exact fixed book lines hi three low bound

#print axioms witnessCost
#print axioms paid
#print axioms fixed
#print axioms origin
end LTF.RULES.MatrixPair
