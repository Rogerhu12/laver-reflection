import LTF.RULES.MatrixShortEquality
import LTF.RULES.MatrixShortDispute
import LTF.TOP3.MatrixNonlogical

/-! Remove logical failures from the actual short-carrier replay.
The general result keeps every original ZF program, including union
and power.  A separate narrowing result consumes their actual host
exclusion; it never inserts that condition into the original context. -/
namespace LTF.RULES.MatrixShortNonlogical
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References LTF.B.HeadCheck
open Env (slots edit)
open Relative (Scale Look)
open Heredity (Rows)
open Syntax (peak limit)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l a b x y m K B v d X u q o : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : M → M → M → Prop} {U : M → M → Prop}
  {p : Env.Finite P b} {E : Rows P raw} {A : Look P raw}

/-- The original raw programs, with the actual checker retained. -/
def Original (q o : M) :=
  (∃ z, o = one 7 z ∧ Runs LTF.B.Raw.zf (pair z q) (num 1)) ∨
    (∃ m, o = one 8 m ∧ Runs (LTF.B.Raw.instanceCode LTF.B.embedding) m q)

def StillOpen (L : Series T h H l) (p : Env.Finite P b) (d B v : M) :=
  ∃ q o, Wire.Occurs d q o ∧ Checked (singleton q o) q ∧ Original q o ∧
    ∃ w z : MatrixShortAge.State L p d,
      (MatrixShortAge.Walk L p d).Step (stages d) w z ∧ Negative B v q w

def NarrowOpen (L : Series T h H l) (p : Env.Finite P b) (d B v : M) :=
  ∃ q o, Wire.Occurs d q o ∧ Checked (singleton q o) q ∧ Remaining q o ∧
    ∃ w z : MatrixShortAge.State L p d,
      (MatrixShortAge.Walk L p d).Step (stages d) w z ∧ Negative B v q w

private theorem sameTag {r : M} (eq : singleton q o = row x (one 0 y) r) : o = y := by
  have inner := (pair_inj (pair_inj (pair_inj (pair_inj eq).1).2).2).1
  exact (pair_inj (pair_inj inner).2).1

private theorem differentTag {r z : M} {k : Nat} (ne : 0 ≠ k)
    (eq : singleton q o = row x (three k y z u) r) : False := by
  have inner := (pair_inj (pair_inj (pair_inj (pair_inj eq).1).2).2).1
  exact ne (num_inj.mp (pair_inj inner).1)

theorem lostNonlogical (C : Chain T h H l X)
    {I : Scale C.series E A (S (limit d))} (book : Book I U)
    (lines : Lines C.series (edit p d) (atomAt C.series raw U d b)
      (limit d) (ceiling d) B v d)
    (hi : le (add (ceiling d) (S (S (peak d)))) H)
    (two : le (num 2) (peak d))
    (lost : MatrixShortDispute.LostOrigin C.series p d B v) :
    StillOpen C.series p d B v := by
  obtain ⟨q,o,hit,checked,w,z,path,sign⟩ := lost
  refine ⟨q,o,hit,checked,?_,w,z,path,sign⟩
  let tape := singleton q o
  have head : Head tape := checkedHead (ext tape (ext q Fin.elim0)) (.var 0) (.var 1) checked
  have test (a : M) (tag : Head a) (eq : singleton q o = a) : Original q o := by
    cases tag with
    | logic _ _ _ _ small =>
      have origin := sameTag eq
      rw [origin] at hit checked
      exact ((MatrixShortEquality.logicalPaid (C := C) book lines hi two
        small hit checked).2 w z path sign).elim
    | zf _ _ src =>
      have origin := sameTag eq
      rw [origin] at checked
      exact .inl ⟨src,origin,ZF.source checked⟩
    | scheme _ _ src =>
      have origin := sameTag eq
      rw [origin] at checked
      exact .inr ⟨src,origin,instanceRun checked⟩
    | mp _ _ _ _ _ => exact (differentTag (k := 1) (by decide) eq).elim
    | gen _ _ _ _ _ => exact (differentTag (k := 2) (by decide) eq).elim
  exact test tape head rfl

theorem narrow
    (none : ¬ (High.Contains d .union ∨ High.Contains d .power))
    (openCase : StillOpen L p d B v) : NarrowOpen L p d B v := by
  obtain ⟨q,o,hit,checked,source,w,z,path,sign⟩ := openCase
  refine ⟨q,o,hit,checked,?_,w,z,path,sign⟩
  rcases source with ⟨src,eq,_⟩|⟨src,eq,run⟩
  · refine .inl ⟨src,eq,?_⟩
    rw [eq] at hit checked
    exact ZF.narrow none hit checked
  exact .inr ⟨src,eq,run⟩

#print axioms lostNonlogical
#print axioms narrow
end LTF.RULES.MatrixShortNonlogical
