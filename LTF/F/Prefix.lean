import LTF.F.Components

/-! A single assignment to the names of an entire finite prefix. -/
namespace LTF.F.Internal.Prefix
open Laver.Arith

/-- Index 0 is reserved for the bounded matrix. The remaining positions
can hold witness names and groups of parameter chain entries. This is
a count of groups, independent of the stages needed to select them. -/
def count : Term 3 := Laver.Arith.next (.add (.var 2) (.var 1))
def enough : Form 4 := .eq (.var 0) count.lift

/-- Slots of test are (j,u,r,i,d,a,b). In particular u and r are chosen
before j. An assignment can include auxiliary histories. -/
def tests (test : Form 7) : Form 5 :=
  .ex (.all (.imp (.lt (.var 0) (.var 3)) test))

def goals (item : Form 5) (test : Form 7) (values : Form 6)
    (P : Payload.Pieces) : Triple.Diagram :=
  ⟨item, tests test, enough, values, P.suffixes, P.reading⟩

theorem length {Γ : Context 3} : Proof Γ (.ex enough) :=
  .exI count (.refl count)

def ZeroRule : Prop := ∀ {n} {Γ : Context n} (t : Term n),
  Proof Γ (.neg (.lt t (.num 0)))

/-- At i=0 the empty assignment is allowed for any test, including a
test whose quantifiers inspect an unbounded stage trace. -/
theorem empty {Γ : Context 3} (zero : ZeroRule) (test : Form 7) :
    Proof Γ (.all ((tests test).sub (Sub.plug (.num 0 : Term 3)).up)) := by
  apply Proof.gen
  apply Proof.exI (.num 0)
  apply Proof.gen
  apply Proof.intro
  apply Proof.reductio (q := .lt (.var 0) (.num 0))
  · exact (Proof.here (.lt (.var 0) (.num 0)) _).more _
  · exact zero _

/-- This sequent uses only the failure family. No LT assumption is
needed to initialize the schedule. -/
theorem start {Γ : Context 3} (D : Triple) (item : Form 5) (test : Form 7)
    (values : Form 6) (P : Payload.Pieces)
    (zero : ZeroRule) (failures : Proof Γ D.fails) :
    Proof Γ (D.batch (goals item test values P)).init := by
  let s := (Sub.plug (.num 0 : Term 3)).up
  let failure := Form.and D.trial (.neg D.hit)
  have hf : Proof Γ (.ex (failure.sub s)) := failures.spec (.num 0)
  have e := empty (Γ := Γ) zero test
  have introTest : Proof Γ
      (.all (.imp (failure.sub s) (.and (failure.sub s) ((tests test).sub s)))) :=
    .gen (.intro (.pair (.here _ _) (e.fresh.more _)))
  exact (Payload.mapEx introTest).mp hf

/-- The fixed location of the arithmetic test permits elimination of
its group index at the completed prefix. -/
theorem groupZero {Γ : Context 6} (test : Form 7)
    (allTests : Proof Γ (.all (.imp (.lt (.var 0) (.var 3)) test)))
    (positive : Proof Γ (.lt (.num 0) (.var 2))) :
    Proof Γ (test.inst (.num 0)) :=
  (allTests.spec (.num 0)).mp positive

#check length
#check start
#print axioms length
#print axioms start
#print axioms groupZero
end LTF.F.Internal.Prefix
