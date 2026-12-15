import LTF.DESCENT.UnionLogic

/-! One witness is installed after a single step, before any element
is queried. Six steps suffice for the harder implication. The two
implications then combine at cost eight, and the closed row costs 13. -/
namespace LTF.DESCENT.Flat
open LTF.A.Model LTF.LA2.Checker
open LTF.TOP3.Command
open LTF.TOP3.Command.Heredity hiding Assign finite
open LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H}
  {w u o : Assign c g p d}

open LTF.TOP3.Command.Heredity.Unique
open LTF.B.HeadCheck

def sourceForm (i j k r : Nat) : B.Fm :=
  .all i (B.ZFHelpers.exF j (.all k (B.ZFHelpers.iffF (.mem k j)
    (B.ZFHelpers.exF r (B.ZFHelpers.andF (.mem r i) (.mem k r))))))

theorem expand (i j k r : Nat) :
    (num (sourceForm i j k r).code : M) = formula (num i) (num j) (num k) (num r) := by
  simp only [sourceForm,B.ZFHelpers.exF,B.ZFHelpers.iffF,B.ZFHelpers.andF,
    B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem literal :
    (num B.ZAx.union.form.code : M) = formula (num 0) (num 1) (num 2) (num 3) := by
  have e : B.ZAx.union.form = sourceForm 0 1 2 3 := rfl
  exact (congrArg (fun a : B.Fm => (num a.code : M)) e).trans (expand 0 1 2 3)

variable (tbl : Certified c g p v d) (logic : Legal c g p v hi)
include tbl logic

theorem both (low : lt (clause i j k r) d) (high : lt (S (S (num 0))) H)
    (ij : i ≠ j) (ik : i ≠ k) (ir : i ≠ r) (kr : k ≠ r)
    (source : Env.At d b w.arg i a) (rep : Stored w a y)
    (orig : trackName w rep.1 j k u) (step : Point.Step (num 8) u o) :
    (verdict c g p v hi (clause i j k r)).pos o := by
  change (Point.frame c.series (Env.slots (finite g p) d)).Step (num 8) u o at step
  obtain ⟨v',first,last⟩ := Frame.parts (i := 6) (j := 2) step
  apply logic.andYes low last
  · obtain ⟨z,l,m⟩ := Frame.parts (i := 5) (j := 1) first
    exact (verdict c g p v hi _).pos.stable m
      (forward tbl logic (conjLow low).1 ij ik ir kr source rep orig l)
  exact backward tbl logic (conjLow low).2 high ij ik ir kr source rep orig first

theorem closed (mark : le (num 2) d) (low : lt (formula i j k r) d)
    (ij : i ≠ j) (ik : i ≠ k) (ir : i ≠ r) (kr : k ≠ r) (jk : j ≠ k) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 13) (formula i j k r) := by
  have high := lt_of_le_of_lt mark hi
  apply logic.validAll (k := 12) low
  apply validAt
  intro w o path
  obtain ⟨a,source⟩ := Env.Good.get w.valid (varLow low)
  obtain ⟨u,time,rest⟩ := Frame.parts (i := 1) (j := 11) path
  have h := Point.forward time zero_lt_one
  have sm := lt_of_le_of_lt (succ_le_of_lt h.sep) (h.dst.bound (zero_le _))
  obtain ⟨y,rep⟩ := store w (le_of_lt high) sm (Env.Good.ok w.valid source)
  have l := subLow low
  obtain ⟨z,alt,orig⟩ := enter w rep.1 time j (exLow l).1
  apply logic.exLater (k := 9) l rest alt
  intro v' step
  apply logic.allYes (D := trackName w rep.1 j j) (k := 8) (exLow l).2 step orig
  rintro u z v time ⟨q,tr⟩ change
  rw [numeral 1,numeral 0] at high
  exact both tbl logic (subLow (exLow l).2) high ij ik ir kr source rep
    ⟨q,tr.atArg jk change rfl⟩ time

theorem fullUnion (mark : le (num 2) d) (low : lt (num B.ZAx.union.form.code) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 13) (num B.ZAx.union.form.code) := by
  rw [literal] at low ⊢
  have ne {a b : Nat} (h : a ≠ b) : (num a : M) ≠ num b := fun e => h (num_inj.mp e)
  apply closed tbl logic mark low <;> exact ne (by decide)

theorem unionPaid (mark : le (num 2) d) (low : lt q d)
    (run : Runs (B.Raw.ZACode.fixed .union) (pair z q) (num 1)) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (LTF.TOP3.Wire.price q (one 7 z)) q :=
  ZF.pay .union 13 (by decide) low run (fullUnion tbl logic mark)

#print axioms fullUnion
#print axioms unionPaid
end LTF.DESCENT.Flat
