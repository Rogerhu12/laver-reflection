import LTF.RULES.LongTrialRules
import LTF.TOP3.FullSelected

/-! The same fully written Square table interprets the checker at every
scale. Its separation and replacement schemes take their original
inputs. Here there is no assumption excluding the literal union and
power-set rows from the tape. -/

namespace LTF.RULES.LongTrial
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.B.HeadCheck LTF.I.References LTF.B.Raw.ZACode
open LTF.B.Internal LTF.B.Internal.Replay

variable {M : Type} [Ops M] [IsPA M] {s t h b v q d H X u z r l o : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H}

def Literal (u z : M) :=
  Runs (fixed .ext) (pair z u) (num 1) ∨
  Runs (fixed .union) (pair z u) (num 1) ∨
  Runs (fixed .power) (pair z u) (num 1) ∨
  Runs (fixed .foundation) (pair z u) (num 1)

def Remaining (u o : M) :=
  (∃ z, o = one 7 z ∧ Literal u z) ∨
  (∃ m, o = one 8 m ∧ Runs (B.Raw.instanceCode B.embedding) m u)

private theorem split {a b : B.Raw.A} {x : M}
    (h : Runs (eitherA a b) x (num 1)) : Runs a x (num 1) ∨ Runs b x (num 1) :=
  runEither (a := a) (b := b) h

theorem literals (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (num 1) h) (hit : Wire.Occurs d u (one 7 z))
    (ok : Checked (singleton u (one 7 z)) u) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (Wire.price u (one 7 z)) u ∨ Literal u z := by
  have low := lt_of_lt_of_le (Wire.checkedLow ok) (belowHost hit)
  have mark : le (num 2) d :=
    le_trans (le_of_lt (num_lt.mpr (by decide : 2 < 5)))
      (le_trans (costFloor ..) (belowHost hit))
  have src := ZF.source ok
  unfold B.Raw.zf at src
  rcases split src with a|rest
  · exact .inr (.inl a)
  rcases split rest with a|rest
  · exact .inl (ZF.pay .empty 4 (by decide) low a (fullEmpty tbl logic (lt_trans zero_lt_one pos)))
  rcases split rest with a|rest
  · exact .inl (ZF.pay .pair 11 (by decide) low a (fullPairs tbl logic mark))
  rcases split rest with a|rest
  · exact .inr (.inr (.inl a))
  rcases split rest with a|rest
  · exact .inr (.inr (.inr (.inl a)))
  rcases split rest with a|rest
  · exact .inl (ZF.pay .infinity 17 (by decide) low a (fullInfinity tbl logic pos))
  rcases split rest with a|rest
  · exact .inr (.inr (.inr (.inr a)))
  left
  intro w y path bad
  rcases split rest with sep|repl
  · exact separationPaid tbl logic mark low sep path bad
  exact replacementPaid tbl logic mark low repl path bad

theorem priceBound (r u o : M) : le (Wire.price u o) (time r (singleton u o)) :=
  le_trans (le_trans (le_add_right _ _) (Wire.amountRoom u (one 0 o) (num 0))) (grows r _)

theorem delay (r u o : M) : le (S r) (time r (singleton u o)) :=
  le_mul_of_pos_right _ (lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 5)) (costFloor u o))

def BadRow (c : Chain T h H l X) (g : Graded P raw rank s) (p : Env.Finite P b)
    (v : M) (hi : lt d H) (r : M) :=
  ∃ u o, Obstruction d r (Test.top _) (verdict c g p v hi) u o ∧ Remaining u o

theorem classify (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (num 1) h) (proof : Checked d q) (outer : MatrixSourceOuter.Outer q) (r : M) :
    BadRow c g p v hi r ∨ Output d r q (Test.top _) (verdict c g p v hi) := by
  have tr := Env.Square.transport (α := alphabet c g p) tbl hi
  rcases LongTrial.terminal logic tr proof outer r with ⟨u,o,bad,tag⟩|out
  · left
    rcases tag with ⟨z,rfl⟩|⟨m,rfl⟩
    · rcases literals tbl logic pos bad.1 bad.2.1 with valid|lit
      · obtain ⟨w,y,path,a,n⟩ := bad.2.2
        exact (Closes.weaken valid (priceBound r _ _) path ⟨a,n⟩).elim
      exact ⟨u,_,bad,.inl ⟨z,rfl,lit⟩⟩
    exact ⟨u,_,bad,.inr ⟨m,rfl,instanceRun bad.2.1⟩⟩
  exact .inr out

#print axioms literals
#print axioms classify
end LTF.RULES.LongTrial
