import LTF.TOP3.FullInfinity
import LTF.TOP3.FullPrograms
import LTF.TOP3.CommandZF

/-! At any checked occurrence on this tape the needed variable
slots are in range. The two remaining ZF cases keep their exact
checker programs. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a a₀ x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

open LTF.TOP3.Command.Heredity.Unique
variable {c : Chain T h H l X} {hi : lt d H}
  {w u o w' : Assign c g p d}
  {A : Prefix (Env.slots (finite g p) d) r}

open LTF.B.HeadCheck LTF.I.References LTF.B.Raw.ZACode

def Remainder (q z : M) :=
  Runs (B.Raw.ZACode.fixed .ext) (pair z q) (num 1) ∨ Runs (B.Raw.ZACode.fixed .foundation) (pair z q) (num 1)

theorem narrowFull (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (num 1) h) (none : ¬ (High.Contains d .union ∨ High.Contains d .power))
    (hit : Wire.Occurs d q (one 7 z)) (ok : Checked (singleton q (one 7 z)) q) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (Wire.price q (one 7 z)) q ∨ Remainder q z := by
  have low := lt_of_lt_of_le (Wire.checkedLow ok) (belowHost hit)
  have mark : le (num 2) d :=
    le_trans (le_of_lt (num_lt.mpr (by decide : 2 < 5)))
      (le_trans (costFloor ..) (belowHost hit))
  rcases ZF.narrow none hit ok with a|a|a|a|a|sep|repl
  · exact .inr (.inl a)
  · exact .inl (ZF.pay .empty 4 (by decide) low a (fullEmpty tbl logic (lt_trans zero_lt_one pos)))
  · exact .inl (ZF.pay .pair 11 (by decide) low a (fullPairs tbl logic mark))
  · exact .inl (ZF.pay .infinity 17 (by decide) low a (fullInfinity tbl logic pos))
  · exact .inr (.inr a)
  · left
    intro w u e t
    exact separationPaid tbl logic mark low sep e t
  left
  intro w u e t
  exact replacementPaid tbl logic mark low repl e t

#print axioms narrowFull
end LTF.TOP3.Command.Heredity.Expiry