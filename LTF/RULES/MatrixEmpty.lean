import LTF.RULES.MatrixOldZero

/-! Pay the actual empty-set axiom on the existing peak-carrier
matrix.  Install the original zero name and choose the inner universal
on the same interval.  Either sign closes: a positive sign conflicts
with the original existential denial, and a negative sign would put
an actual raw member into the original empty name. -/
namespace LTF.RULES.MatrixEmpty
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References LTF.B.HeadCheck
open Relative (Scale spanSize)
open Heredity (Graded)
open Syntax (peak limit)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K B v X i k q o : M}
  {T : Table s t} {P : Slots T h M}
  {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {C : Chain T h H l X} {U : M → M → Prop}
  {J : Scale C.series (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S K)}

def body (i k : M) := quant k (opposite (LTF.H.pack 1 [k,i]))
def formula (i k : M) := opposite (quant i (opposite (body i k)))

private theorem bodySpare (two : le (num 2) (peak d)) :
    Spare (peak d) (body i k) := by
  have atom := Rank.leafAt (notNode (by decide : 1 < 2) k i)
  have flipped := Rank.oppositeAt (LTF.H.pack 1 [k,i])
  have bound := Rank.universalAt k (opposite (LTF.H.pack 1 [k,i]))
  have yes : Rank.yes (body i k) = S (num 0) := by
    rw [body,bound.1,flipped.2,atom.1]
  have no : Rank.no (body i k) = num 0 := by
    rw [body,bound.2,flipped.2,atom.1]
  have two' : le (S (S (num 0))) (peak d) := by
    rw [← numeral 0,← numeral 1]
    exact two
  exact ⟨by rw [yes]; exact two',
    by rw [no]; exact le_trans (le_of_lt (lt_succ_self _)) two'⟩

variable (book : Book J U)
  (lines : Lines C.series (Env.edit (Heredity.Expiry.finite g p) d)
    (atomAt C.series raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
  (two : le (num 2) (peak d)) (positive : lt (num 0) h)
include book lines hi two positive

theorem cost (low : lt (formula i k) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (formula i k))
    (different : i ≠ k) :
    RateCost C.series (Heredity.Expiry.finite g p) K (peak d) d B v
      (depth (body i k)) (formula i k) := by
  refine ⟨low,?_⟩
  intro w z path bad
  have outerLow : lt (quant i (opposite (body i k))) d :=
    lt_trans (Height.negSmall _) low
  have outerBound : MatrixCheckedRank.CodeBound (peak d) (quant i (opposite (body i k))) :=
    lt_trans (Height.negSmall _) bound
  have innerLow : lt (body i k) d :=
    lt_trans (Height.negSmall _) (subLow outerLow)
  have room : le (add (spanSize (S K)) (peak d)) H :=
    le_trans (add_le_add_left
      (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) (spanSize (S K))) hi
  have peakPositive : lt (num 0) (peak d) :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 2)) two
  have prefixPositive : lt (num 0) (add (spanSize (S K)) (peak d)) :=
    lt_of_lt_of_le (zero_lt_succ _) (le_add_right ..)
  have denied := (lines.flipped w low (wideOf hi low)).2.mp bad
  obtain ⟨w₀,change,zero⟩ := MatrixOldZero.install positive w (varLow outerLow)
  have fresh : Independent C.series (Heredity.Expiry.finite g p) d K
      (spanSize (S K)) B v i (quant i (opposite (body i k))) :=
    fun h => twinShadow lines hi h
  have retained := (MatrixShortSource.keepAt hi outerLow fresh change).mp denied
  obtain ⟨z₀,path₀,_⟩ := change.lift path
  have choice := choose C (Env.liftFinite (Heredity.Expiry.finite g p) d)
    lines (book.leaves (Heredity.Expiry.finite g p) d) room innerLow (bodySpare two)
  have interval : (Space C.series (Env.slots (Heredity.Expiry.finite g p) d)
      K (peak d)).Step (add (depth (body i k)) (num 0)) w₀ z₀ := by
    rw [add_zero]
    exact path₀
  obtain ⟨u,t,reach,last,yes|no⟩ := choice (num 0) w₀ z₀ interval
  · have carried := reach.carry room (lines _ outerLow).1.1
      (MatrixCheckedRank.fits peakPositive outerBound).1 retained
    have innerNeg := (lines.flipped u (subLow outerLow)
      (wideOf hi (subLow outerLow))).2.mpr yes
    have stay : Update (Env.edit (Heredity.Expiry.finite g p) d) i u u :=
      ⟨⟨rfl,rfl,(Env.edit (Heredity.Expiry.finite g p) d).refl i u.1.arg⟩,rfl⟩
    exact MatrixShortImmediate.noBoth lines hi two
      (book.leaves (Heredity.Expiry.finite g p) d) u outerLow outerBound carried
      ((lines.instanceAt u outerLow (wideOf hi outerLow)).mpr ⟨u,stay,innerNeg⟩)
  obtain ⟨u',change',neg⟩ := (lines.instanceAt u innerLow (wideOf hi innerLow)).mp no
  have zero' := MatrixOldZero.edited
    (MatrixOldZero.carried positive prefixPositive reach zero) change' different
  have memLow : lt (LTF.H.pack 1 [k,i]) d :=
    lt_trans (Height.negSmall _) (subLow innerLow)
  exact MatrixOldZero.noMember book lines memLow zero'
    ((lines.flipped u' (subLow innerLow) (wideOf hi (subLow innerLow))).2.mp neg)

theorem paid (low : lt (formula i k) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (formula i k)) (different : i ≠ k) :
    RateCost C.series (Heredity.Expiry.finite g p) K (peak d) d B v
      (stages d) (formula i k) := by
  have innerLow : lt (body i k) d :=
    lt_trans (Height.negSmall _) (subLow (lt_trans (Height.negSmall _) low))
  exact rateWeaken (cost book lines hi two positive low bound different) (depthFits innerLow)

theorem fixed (low : lt (num LTF.B.ZAx.empty.form.code) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (num LTF.B.ZAx.empty.form.code)) :
    RateCost C.series (Heredity.Expiry.finite g p) K (peak d) d B v
      (stages d) (num LTF.B.ZAx.empty.form.code) := by
  have shape : (num LTF.B.ZAx.empty.form.code : M) = formula (num 0) (num 7) :=
    H6.Literal.emptyLabelCode
  rw [shape] at low bound ⊢
  exact paid book lines hi two positive low bound
    (fun eq => (by decide : (0 : Nat) ≠ 7) (num_inj.mp eq))

theorem origin (hit : Wire.Occurs d q (one 7 o))
    (checked : Checked (singleton q (one 7 o)) q)
    (run : Runs (LTF.B.Raw.ZACode.fixed .empty) (pair o q) (num 1)) :
    RateCost C.series (Heredity.Expiry.finite g p) K (peak d) d B v (stages d) q := by
  have low := lt_of_lt_of_le (Wire.checkedLow checked) (belowHost hit)
  have bound := MatrixShortSource.occurrenceBound hit checked
  obtain ⟨rfl,rfl⟩ := ZF.literal .empty run
  exact fixed book lines hi two positive low bound

#print axioms cost
#print axioms paid
#print axioms fixed
#print axioms origin
end LTF.RULES.MatrixEmpty
