import LTF.I.Endpoint
import LTF.F.Selection
import LTF.A.Order

/-! Selection, valuation and component checks for the fixed endpoint.
The plan changes auxiliary formulas only. The proof checker, trial,
witness bound and reflected formula are those of `datum`. -/
namespace LTF.I
open Laver.Arith
open F.Internal

/-- Search for a prefix extension, test a group, read a numeral trace,
and recognize an eligible witness. The test slots are j,z,u,r,i,d,a,b.
Both z and u must be selected before j is queried. -/
structure Plan where
  candidate : Form 5
  test : Form 8
  cell : Form 9
  eligible : Form 12

namespace Plan
open Triple.Component

/-- Read a parameter from a, with slots v,j,z,r,i,d,a,b. -/
def parameter : Form 8 := Trial.read (.var 6) (.var 1) (.var 0)

/-- Read a witness from z, with slots v,j,m,t,rest,s,z,r,i,d,a,b. -/
def witness : Form 12 := Trial.read (.var 6) (.var 1) (.var 0)

variable (p : Plan)

def schedule : Schedule where
  item := Selection.item p.candidate
  tests := Valuation.allNames p.test
  enough := Prefix.enough
  values := Valuation.numeric p.test
  chain := Valuation.chain parameter p.cell

theorem diagram_eq :
    p.schedule.diagram = Valuation.diagram p.schedule.item p.test pieces := rfl

/-- Extend must handle the case in which the search found no candidate. -/
def Extend : Prop := p.schedule.Extend
def Zero : Prop := p.schedule.Zero
def Move : Prop := p.schedule.Move
def Tail : Prop := p.schedule.Tail
def Matrix : Prop := p.schedule.Matrix

/-- At all active positions j<t, find a value of this same z with
the prescribed local eligibility evidence. -/
def Names : Prop :=
  Proof (fixed p.schedule.atList) (.all (.imp requested (.ex (.and witness p.eligible))))

/-- The value is strictly below the level of the previously fixed trial. -/
def Initial : Prop :=
  Proof (fixed p.schedule.atList) (.all (.all (.imp p.eligible range)))

private theorem order : OrderRules := by
  constructor
  · exact @A.Outer.wk
  · exact @A.Outer.ltZ
  · intro n Γ s t r h left right
    exact A.Outer.ltSplit h left right

theorem items : p.schedule.Items :=
  Selection.items order p.candidate

/-- Under the failure and acceptance assumptions, every coded search
has a result. The empty prefix places no demand on either name list. -/
theorem start : p.schedule.Start :=
  Valuation.start datum p.schedule.item p.test pieces order.ltZ (.here _ _)

theorem values : p.schedule.ReadList :=
  Valuation.readList datum p.schedule.item p.test pieces

theorem downward : p.schedule.Down := by
  apply Valuation.down parameter p.cell
  intro n Γ a b h
  exact A.Outer.ltStep h

/-- A compiles the two in a pair via two successors of zero. F uses
the literal two. Replace both occurrences under the block binders
using numerical equality in PA. -/
theorem convertHeader {Γ : Context 8} (h : Proof Γ (Payload.widen pieces.header)) :
    Proof Γ blockEq := by
  let byBase : Form 9 := .eq (.var 8)
    (.mul (.pow (.var 0) (.var 2)) (.add (.mul (.var 0) (.var 1)) (.num 1)))
  have two : Proof Γ (.eq (.num 2) (Laver.Arith.next (Laver.Arith.next (.num 0)))) :=
    A.Outer.Order.trans (.base (.numeral 1)) (A.Outer.Order.congrS (.base (.numeral 0)))
  exact Proof.replace byBase (A.Outer.Order.symm two) h

/-- Keep the original existential count and matrix code when reading
the header of a successful matrix evaluation. -/
theorem block {Γ : Context 6} (m : Proof Γ matrixOK) : Proof Γ (.ex (.ex blockEq)) := by
  let a := Form.and (Payload.widen pieces.header) (Payload.widen pieces.matrix)
  refine bindTwo (a := a) m ?_
  exact convertHeader (Proof.here a _).fst

theorem small (matrix : p.Matrix) (names : p.Names) (initial : p.Initial) :
    p.schedule.Small := by
  have fields := trialLevel datum p.schedule.diagram Trial.hasLevel
  have entries := allSmall witness p.eligible names initial
  exact boundList witness fields (block matrix) entries

theorem rules (extend : p.Extend) (zero : p.Zero) (move : p.Move)
    (tail : p.Tail) (matrix : p.Matrix) (names : p.Names) (initial : p.Initial) :
    datum.Rules p.schedule.diagram :=
  p.schedule.rules Prefix.length p.items p.start extend p.values
    (p.small matrix names initial) zero p.downward move tail matrix

/-- D supplies the trial at every positive length. All remaining inputs
are individual proof obligations concerning one plan. -/
theorem lower (d : Coordinates) (extend : p.Extend) (zero : p.Zero) (move : p.Move)
    (tail : p.Tail) (matrix : p.Matrix) (names : p.Names) (initial : p.Initial) :
    PA (.imp ltSentence reflection) := by
  rw [← sameSentence]
  exact datum.uniform p.schedule.diagram
    (p.rules extend zero move tail matrix names initial) (trials d)

end Plan
end LTF.I
