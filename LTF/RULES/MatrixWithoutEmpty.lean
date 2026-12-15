import LTF.RULES.MatrixEmpty

/-! Consume the empty-set payment in a real residual origin.  Every
surviving branch keeps its original occurrence, singleton check and
negative interval in the same table.  Union and power are retained
unless their independent exclusion is explicitly available. -/
namespace LTF.RULES.MatrixWithoutEmpty
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References LTF.B.HeadCheck
open Relative (Scale)
open Heredity (Graded)
open Syntax (peak limit)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d B v X : M}
  {T : Table s t} {P : Slots T h M}
  {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {C : Chain T h H l X} {U : M → M → Prop}
  {J : Scale C.series (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S (limit d))}

def Original (q o : M) :=
  (∃ z, o = one 7 z ∧ Runs LTF.B.Raw.zf (pair z q) (num 1) ∧
      ¬ Runs (LTF.B.Raw.ZACode.fixed .empty) (pair z q) (num 1)) ∨
    (∃ m, o = one 8 m ∧ Runs (LTF.B.Raw.instanceCode LTF.B.embedding) m q)

def StillOpen (L : Series T h H l) (p : Env.Finite P b) (d B v : M) :=
  ∃ q o, Wire.Occurs d q o ∧ Checked (singleton q o) q ∧ Original q o ∧
    ∃ w z : MatrixShortAge.State L p d,
      (MatrixShortAge.Walk L p d).Step (stages d) w z ∧ Negative B v q w

theorem removeEmpty (book : Book J U)
    (lines : Lines C.series (Env.edit (Heredity.Expiry.finite g p) d)
      (atomAt C.series raw U d b) (limit d) (ceiling d) B v d)
    (hi : le (add (ceiling d) (S (S (peak d)))) H)
    (two : le (num 2) (peak d)) (positive : lt (num 0) h)
    (openCase : MatrixShortNonlogical.StillOpen C.series
      (Heredity.Expiry.finite g p) d B v) :
    StillOpen C.series (Heredity.Expiry.finite g p) d B v := by
  obtain ⟨q,o,hit,checked,source,w,z,path,sign⟩ := openCase
  refine ⟨q,o,hit,checked,?_,w,z,path,sign⟩
  rcases source with ⟨src,eq,run⟩|⟨src,eq,run⟩
  · refine .inl ⟨src,eq,run,?_⟩
    intro empty
    rw [eq] at hit checked
    exact (MatrixEmpty.origin book lines hi two positive hit checked empty).2 w z path sign
  exact .inr ⟨src,eq,run⟩

def ZFTest (q z : M) :=
  Runs (LTF.B.Raw.ZACode.fixed .ext) (pair z q) (num 1) ∨
    Runs (LTF.B.Raw.ZACode.fixed .pair) (pair z q) (num 1) ∨
    Runs (LTF.B.Raw.ZACode.fixed .infinity) (pair z q) (num 1) ∨
    Runs (LTF.B.Raw.ZACode.fixed .foundation) (pair z q) (num 1) ∨ ZF.Variable q z

def Remaining (q o : M) :=
  (∃ z, o = one 7 z ∧ ZFTest q z) ∨
    (∃ m, o = one 8 m ∧ Runs (LTF.B.Raw.instanceCode LTF.B.embedding) m q)

theorem narrow {L : Series T h H l} {p : Env.Finite P b}
    (none : ¬ (High.Contains d .union ∨ High.Contains d .power))
    (openCase : StillOpen L p d B v) :
    ∃ q o, Wire.Occurs d q o ∧ Checked (singleton q o) q ∧ Remaining q o ∧
      ∃ w z : MatrixShortAge.State L p d,
        (MatrixShortAge.Walk L p d).Step (stages d) w z ∧ Negative B v q w := by
  obtain ⟨q,o,hit,checked,source,w,z,path,sign⟩ := openCase
  refine ⟨q,o,hit,checked,?_,w,z,path,sign⟩
  rcases source with ⟨src,eq,_,nonempty⟩|⟨src,eq,run⟩
  · refine .inl ⟨src,eq,?_⟩
    rw [eq] at hit checked
    rcases ZF.narrow none hit checked with ext|empty|pair|infinite|foundation|scheme
    · exact .inl ext
    · exact (nonempty empty).elim
    · exact .inr (.inl pair)
    · exact .inr (.inr (.inl infinite))
    · exact .inr (.inr (.inr (.inl foundation)))
    exact .inr (.inr (.inr (.inr scheme)))
  exact .inr ⟨src,eq,run⟩

#print axioms removeEmpty
#print axioms narrow
end LTF.RULES.MatrixWithoutEmpty
