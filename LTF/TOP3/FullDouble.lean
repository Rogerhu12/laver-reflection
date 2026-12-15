import LTF.TOP3.FullPair

/-! The original closed pair line on the whole quantified domain.
Its witness is selected after one step and before the challenge. -/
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


variable (tbl : Certified c g p v d) (logic : Legal c g p v hi)
include tbl logic

theorem fullDoubleton (bound : le (num 2) H) (hc : lt (Names.pairCode i j k r) d)
    (ik : i ≠ k) (jk : j ≠ k) (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 11) (Names.pairCode i j k r) := by
  apply logic.validAll (k := 10) hc
  apply logic.validAll (k := 9) (subLow hc)
  apply validAt
  intro w o e
  obtain ⟨x,a⟩ := Env.Good.get w.valid (varLow hc)
  obtain ⟨z,b⟩ := Env.Good.get w.valid (varLow (subLow hc))
  obtain ⟨u,first,next⟩ := Frame.parts (i := 1) (j := 8) e
  have h := Point.forward first zero_lt_one
  have endAt := lt_of_le_of_lt (succ_le_of_lt h.sep) (h.dst.bound (zero_le _))
  obtain ⟨y,q⟩ := makeCouple w bound endAt (Env.Good.ok w.valid a) (Env.Good.ok w.valid b)
  have l := subLow (subLow hc)
  obtain ⟨s,alt,m⟩ := enter w q.1 first k (exLow l).1
  apply logic.exLater (k := 6) l next alt
  intro v' step
  apply logic.allYes (D := trackName w q.1 k k) (k := 5) (exLow l).2 step m
  rintro u z v time ⟨j,t⟩ change
  exact coupleTest tbl logic (subLow (exLow l).2) ik jk ir jr a b q
    ⟨j,t.atArg kr change rfl⟩ time

theorem fullPairs (mark : le (num 2) d) (hc : lt (num B.ZAx.pair.form.code) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 11) (num B.ZAx.pair.form.code) := by
  have eq : (num B.ZAx.pair.form.code : M) = Names.pairCode (num 0) (num 1) (num 2) (num 3) :=
    H6.Literal.pairLabelCode
  rw [eq] at hc ⊢
  have ne {a b : Nat} (h : a ≠ b) : (num a : M) ≠ num b := fun e => h (num_inj.mp e)
  intro u v' path bad
  exact fullDoubleton tbl logic (le_trans mark (le_of_lt hi)) hc
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) path bad

#print axioms fullPairs
end LTF.TOP3.Command.Heredity.Expiry