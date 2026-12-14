import LTF.TOP3.MatrixDispute

/-! A binary reading of the terminal code on a continuation of
the same proof. The first interval pays for choosing a sign. The
entire remaining interval is still available for testing it. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Laver.Arith
open LTF.I.References (Checked)
open LTF.TOP3.Command.Syntax (limit peak)
open Relative (Scale Look)
open Heredity (Rows Graded)
variable {raw : M → M → M → Prop}


open Syntax (payment)
variable {q : M}

def PositiveOutput (L : Series T h H l) (p : Env.Finite P b) (d B v q : M) :=
  ∃ w z y t : state L p d, (walk L p d).Step (fullTime d) w z ∧
    w.1.time = num 0 ∧ Stack.Blank (limit d) (S (peak d)) w.2.val ∧
    (∀ i, lt i d → Env.At d b w.1.arg i (Names.beta (num 0))) ∧
    (∀ k, le k H → w.1.col k = L.col (num 0) k) ∧
    Further (ceiling d) w y ∧
    (walk L p d).Step (payment (stages d) (stages d) (stages d)) y t ∧
    Positive B v q y

theorem positiveOrOrigin (C : Chain T h H l X) (p : Env.Finite P b)
    {E : Rows P raw} {A : Look P raw} {J : Scale C.series E A (S (limit d))}
    (book : Book J U)
    (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b)
      (limit d) (ceiling d) B v d)
    (hi : le (add (ceiling d) (S (S (peak d)))) H)
    (hp : lt (num 0) (peak d)) (tape : Checked d q) (run : Route C.series p d) :
    LostOrigin C.series p d B v ∨ PositiveOutput C.series p d B v q := by
  by_cases bad : LostOrigin C.series p d B v
  · exact .inl bad
  have leaves : Leaves C.series (Env.slots p d) (atomAt C.series raw U d b)
      (limit d) (ceiling d) d := fun c _ _ => book.keeps p c d
  have l := Wire.checkedLow tape
  have a : Spare (S (peak d)) q := Rank.checkedSpare hp tape
  have h := le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) (ceiling d)) hi
  have f := choose C (Env.liftFinite p d) lines leaves h l a
  obtain ⟨w,z,s,start,blank,seed,cols⟩ := run
  let n := payment (stages d) (stages d) (stages d)
  have room : le (add (depth q) n) (fullTime d) :=
    add_le_add_right (depthFits l) n
  obtain ⟨u,r,_⟩ := Frame.cut s room
  obtain ⟨y,t,m,k,yes|no⟩ := f n w u r
  · exact .inr ⟨w,z,y,t,s,start,blank,seed,cols,m,k,yes⟩
  exact (payProof C p book lines hi tape bad y t k no).elim

#print axioms positiveOrOrigin
end LTF.TOP3.Command.Age.Matrix
