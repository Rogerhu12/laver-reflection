import LTF.RULES.MatrixShortAge
import LTF.RULES.MatrixShortRates
import LTF.TOP3.MatrixPrice

/-! The full actual tape is replayed on the shorter age carrier.
The alternative still names a real checked origin of that tape; it
is never replaced by an arbitrary row or deleted as a logical case. -/
namespace LTF.RULES.MatrixShortDispute
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References LTF.B.HeadCheck
open Syntax (peak limit payment)
open Relative (Scale Look)
open Heredity (Rows)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d q B v X K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {raw : M → M → M → Prop} {U : M → M → Prop}
  {E : Rows P raw} {A : Look P raw}

def LostOrigin (L : Series T h H l) (p : Env.Finite P b) (d B v : M) :=
  ∃ a o, Wire.Occurs d a o ∧ Checked (singleton a o) a ∧
    ∃ w z : MatrixShortAge.State L p d,
      (MatrixShortAge.Walk L p d).Step (stages d) w z ∧
      Shown (Rank.no a) (minus B v a) w

def LostOutput (L : Series T h H l) (p : Env.Finite P b) (d B v q : M) :=
  ∃ w u z : MatrixShortAge.State L p d,
    (MatrixShortAge.Walk L p d).Step (stages d) w u ∧
    (MatrixShortAge.Walk L p d).Step
      (payment (stages d) (stages d) (stages d)) u z ∧
    w.1.time = num 0 ∧ Stack.Blank (limit d) (peak d) w.2.val ∧
    (∀ i, lt i d → Env.At d b w.1.arg i (Names.beta (num 0))) ∧
    (∀ k, le k H → w.1.col k = L.col (num 0) k) ∧
    ¬ Shown (Rank.no q) (minus B v q) u

theorem payProof (C : Chain T h H l X) (p : Env.Finite P b)
    {J : Scale C.series E A (S (limit d))} (book : Book J U)
    (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b)
      (limit d) (ceiling d) B v d)
    (hi : le (add (ceiling d) (S (S (peak d)))) H)
    (two : le (num 2) (peak d)) (checked : Checked d q)
    (clean : ¬ LostOrigin C.series p d B v) :
    Cost C.series p (limit d) (peak d) d B v
      (payment (stages d) (stages d) (stages d)) q := by
  have leaves : Leaves C.series (Env.slots p d) (atomAt C.series raw U d b)
      (limit d) (ceiling d) d := fun c _ _ => book.keeps p c d
  have origins : Syntax.Origins d
      (RateCost C.series p (limit d) (peak d) d B v) (stages d) := by
    intro a o hit ok
    refine ⟨lt_of_lt_of_le (Wire.checkedLow ok) (belowHost hit),?_⟩
    intro w z path sign
    exact clean ⟨a,o,hit,ok,w,z,path,sign⟩
  exact (MatrixShortRates.compressed C p lines leaves hi two origins
    (Segment.suffix (drops_start _)) checked).2

/-- Both branches use the same B/v table, Scale and original assignment.
The fullTime path is split without replacing either endpoint. -/
theorem dispute (C : Chain T h H l X) (p : Env.Finite P b)
    {J : Scale C.series E A (S (limit d))} (book : Book J U)
    (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b)
      (limit d) (ceiling d) B v d)
    (hi : le (add (ceiling d) (S (S (peak d)))) H)
    (two : le (num 2) (peak d)) (checked : Checked d q)
    (run : MatrixShortAge.Route C.series p d) :
    LostOrigin C.series p d B v ∨ LostOutput C.series p d B v q := by
  by_cases bad : LostOrigin C.series p d B v
  · exact .inl bad
  obtain ⟨w,z,path,zero,blank,seed,cols⟩ := run
  obtain ⟨u,first,last⟩ := (MatrixShortAge.Walk C.series p d).split
    (n := stages d) (m := payment (stages d) (stages d) (stages d)) path
  exact .inr ⟨w,u,z,first,last,zero,blank,seed,cols,
    fun no => payProof C p book lines hi two checked bad u z last no⟩

#print axioms payProof
#print axioms dispute
end LTF.RULES.MatrixShortDispute
