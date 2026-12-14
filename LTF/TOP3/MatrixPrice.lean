import LTF.TOP3.MatrixRates
import LTF.TOP3.MatrixPicked

/-! Charge a first occurrence once and keep the remaining interval
for testing the conclusion. Both alternatives use the same table.
The first one exhibits a checked singleton of the given proof. The
second one records the exact initial row and the two time intervals. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}


open LTF.I.References LTF.B.HeadCheck
open LTF.TOP3.Command.Syntax (payment peak limit)
open Relative (Scale Look)
open Heredity (Rows)
variable {raw : M → M → M → Prop} {E : Rows P raw} {A : Look P raw}
  {p : Env.Finite P b} {q : M}

def LostOrigin (L : Series T h H l) (p : Env.Finite P b) (d B v : M) :=
  ∃ a o, Wire.Occurs d a o ∧ Checked (singleton a o) a ∧
    ∃ w z : state L p d, (walk L p d).Step (stages d) w z ∧
      Shown (Rank.no a) (minus B v a) w

def LostOutput (L : Series T h H l) (p : Env.Finite P b) (d B v q : M) :=
  ∃ w u z : state L p d, (walk L p d).Step (stages d) w u ∧
    (walk L p d).Step (payment (stages d) (stages d) (stages d)) u z ∧
    w.1.time = num 0 ∧ Stack.Blank (limit d) (S (peak d)) w.2.val ∧
    (∀ i, lt i d → Env.At d b w.1.arg i (Names.beta (num 0))) ∧
    (∀ k, le k H → w.1.col k = L.col (num 0) k) ∧
    ¬ Shown (Rank.no q) (minus B v q) u

theorem payProof (C : Chain T h H l X) (p : Env.Finite P b)
    {J : Scale C.series E A (S (limit d))} (book : Book J U)
    (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b)
      (limit d) (ceiling d) B v d)
    (hi : le (add (ceiling d) (S (S (peak d)))) H)
    (tape : Checked d q) (clean : ¬ LostOrigin C.series p d B v) :
    Cost C.series p (limit d) (S (peak d)) d B v
      (payment (stages d) (stages d) (stages d)) q := by
  have leaves : Leaves C.series (Env.slots p d) (atomAt C.series raw U d b)
      (limit d) (ceiling d) d := fun c _ _ => book.keeps p c d
  have paid : Syntax.Origins d (RateCost C.series p (limit d) (S (peak d)) d B v)
      (stages d) := by
    intro a o hit ok
    refine ⟨lt_of_lt_of_le (Wire.checkedLow ok) (belowHost hit),?_⟩
    intro w z path sign
    exact clean ⟨a,o,hit,ok,w,z,path,sign⟩
  exact (Syntax.compressed (matrixRates C p lines leaves hi) paid
    (rateReuse C p lines hi (S (peak d))) (Segment.suffix (drops_start _)) tape).2

theorem dispute (C : Chain T h H l X) (p : Env.Finite P b)
    {J : Scale C.series E A (S (limit d))} (book : Book J U)
    (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b)
      (limit d) (ceiling d) B v d)
    (hi : le (add (ceiling d) (S (S (peak d)))) H)
    (tape : Checked d q) (run : Route C.series p d) :
    LostOrigin C.series p d B v ∨ LostOutput C.series p d B v q := by
  by_cases bad : LostOrigin C.series p d B v
  · exact .inl bad
  obtain ⟨w,z,path,zero,blank,seed,cols⟩ := run
  obtain ⟨u,a,g⟩ := (walk C.series p d).split (n := stages d)
    (m := payment (stages d) (stages d) (stages d)) path
  exact .inr ⟨w,u,z,a,g,zero,blank,seed,cols,
    fun h => payProof C p book lines hi tape bad u z g h⟩

#print axioms payProof
#print axioms dispute
end LTF.TOP3.Command.Age.Matrix
