import LTF.TOP3.SeparationQuant
import LTF.TOP3.ColumnTransport
import LTF.TOP3.RunFresh

/-! A separation matrix checked by the raw well-formedness program
can be used at its actual span. Every free parameter remains part of
the original assignment. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X d b i j k q x y n a v r c : M}
  {T : Table s t} {P : Slots T h M} {p : Env.Finite P b} {L : Series T h H l}
  {raw : M → M → M → Prop}

open LTF.TOP3.Run (width above)

noncomputable def input (c : M) := add (width c) (num 2)
noncomputable def output (c : M) := add (input c) (num 1)
noncomputable def request (c : M) := opening (num 0) (input c) (output c) c

theorem indices (c : M) : Indices (num 0) (input c) (output c) := by
  have i : lt (num 0) (input c) :=
    lt_of_lt_of_le zero_lt_two (le_add_left ..)
  have k : lt (input c) (output c) := lt_add_of_pos_right _ zero_lt_one
  have j := lt_trans i k
  constructor
  · intro h
    rw [h] at k
    exact lt_irrefl _ k
  · intro h
    rw [h] at i
    exact lt_irrefl _ i
  intro h
  rw [h] at j
  exact lt_irrefl _ j

abbrev TableOK (u : Chain T h H l X) (pos : lt (num 0) h) (v d : M) :=
  Good u.series (Env.edit (bounded T pos) d)
    (Env.atom u.series d (size T pos) (relation T pos)) v d

variable {u : Chain T h H l X} {pos : lt (num 0) h}
  (g : TableOK u pos v d) (hi : lt d H) (mark : le (num 2) d)
  (logic : Logic d (Test.top (Point.frame u.series (Env.slots (bounded T pos) d)))
    (CheckAt u.series (bounded T pos) v hi) (Env.edit (bounded T pos) d).under)

include g mark logic in
theorem openSep (good : WF c) (low : lt (request c) d) :
    LTF.TOP3.Command.Valid (Test.top (Point.frame u.series (Env.slots (bounded T pos) d)))
      (CheckAt u.series (bounded T pos) v hi) (num 10) (request c) := by
  have q := (exLow (subLow low)).2
  have hc : lt c d := (conjLow (iffLow (subLow q)).2).2
  have small : le (width c) (output c) :=
    le_trans (le_add_right (width c) (num 2)) (le_add_right (input c) (num 1))
  have same : Unchanged (Test.top (Point.frame u.series (Env.slots (bounded T pos) d)))
      ((Env.edit (bounded T pos) d).under (output c)) (CheckAt u.series (bounded T pos) v hi c) := by
    intro wa wb da ch db yes
    exact Env.checkedOff (p := (bounded T pos)) (c := u) (m := (relation T pos))
      g hi hc good (above good small) da ch db yes
  apply openValid hi logic g low (indices c) same
  intro w z step a ok lc
  have e := Point.forward step zero_lt_one
  have endAt := lt_of_le_of_lt (succ_le_of_lt e.sep) (e.dst.bound (zero_le _))
  obtain ⟨y,test⟩ := tapeSelect (p := Names.finite T pos) (d := num 0) (u := u)
    w (groundRows T pos) (groundInherited T pos) (Names.localSlots T pos)
    ok (num 0) (zero_le _) endAt g hi mark c lc
  exact ⟨y,test.available⟩

#print axioms openSep
end LTF.TOP3.Command.Heredity
