import LTF.RULES.MatrixSourceOuter
import LTF.RULES.MatrixShortDispute
import LTF.TOP3.MatrixPositiveOutput

/-! Choose the actual terminal sign on the same complete interval.
The extra age level comes from the non-universal outer constructor
of the original endpoint translation. The trial, book and output
code are not replaced. -/
namespace LTF.RULES.MatrixShortPositive
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References
open Syntax (limit peak payment)
open Relative (Scale Look)
open Heredity (Rows)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b K R B v d X q block env : M}
  {T : Table s t} {P : Slots T h M}
  {raw : M → M → M → Prop} {U : M → M → Prop}

def PositiveOutput (L : Series T h H l) (p : Env.Finite P b) (d B v q : M) :=
  ∃ w z y t : MatrixShortAge.State L p d,
    (MatrixShortAge.Walk L p d).Step (fullTime d) w z ∧
    w.1.time = num 0 ∧ Stack.Blank (limit d) (peak d) w.2.val ∧
    (∀ i, lt i d → Env.At d b w.1.arg i (Names.beta (num 0))) ∧
    (∀ k, le k H → w.1.col k = L.col (num 0) k) ∧
    Further (ceiling d) w y ∧
    (MatrixShortAge.Walk L p d).Step
      (payment (stages d) (stages d) (stages d)) y t ∧
    Positive B v q y

theorem sourceSpare (two : le (num 2) (peak d))
    (source : High.Source block env q) (checked : Checked d q) :
    Spare (peak d) q :=
  MatrixCheckedRank.spareNonUniversal two
    (MatrixCheckedRank.segment (Segment.suffix (drops_start _)) checked)
    (MatrixSourceOuter.nonUniversal (MatrixSourceOuter.source source))

theorem positiveOrOrigin (C : Chain T h H l X) (p : Env.Finite P b)
    {E : Rows P raw} {A : Look P raw} {J : Scale C.series E A (S (limit d))}
    (book : Book J U)
    (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b)
      (limit d) (ceiling d) B v d)
    (hi : le (add (ceiling d) (S (S (peak d)))) H)
    (two : le (num 2) (peak d)) (source : High.Source block env q)
    (checked : Checked d q) (run : MatrixShortAge.Route C.series p d) :
    MatrixShortDispute.LostOrigin C.series p d B v ∨
      PositiveOutput C.series p d B v q := by
  by_cases bad : MatrixShortDispute.LostOrigin C.series p d B v
  · exact .inl bad
  have leaves : Leaves C.series (Env.slots p d) (atomAt C.series raw U d b)
      (limit d) (ceiling d) d := fun c _ _ => book.keeps p c d
  have low := Wire.checkedLow checked
  have spare := sourceSpare two source checked
  have room : le (add (ceiling d) (peak d)) H :=
    le_trans (add_le_add_left
      (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) (ceiling d)) hi
  have decide := choose C (Env.liftFinite p d) lines leaves room low spare
  obtain ⟨w,z,path,start,blank,seed,columns⟩ := run
  let remaining := payment (stages d) (stages d) (stages d)
  have duration : le (add (depth q) remaining) (fullTime d) :=
    add_le_add_right (depthFits low) remaining
  obtain ⟨u,first,_⟩ := Frame.cut path duration
  obtain ⟨y,t,later,last,yes | no⟩ := decide remaining w u first
  · exact .inr ⟨w,z,y,t,path,start,blank,seed,columns,later,last,yes⟩
  exact (MatrixShortDispute.payProof C p book lines hi two checked bad y t last no).elim

#print axioms sourceSpare
#print axioms positiveOrOrigin
end LTF.RULES.MatrixShortPositive
