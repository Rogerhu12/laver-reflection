import LTF.I.Assembly
import LTF.I.Dispatch
import LTF.I.Adjacent
import LTF.I.Record

/-! A refinement of the assembly with five line cases, an individual
scheme index, the two-input query and quotient representatives. -/
namespace LTF.I
open Laver.Arith
open Lines

namespace Lines.Reading
variable (r : Reading) (q : Query 8) (a : Levels)

/-- In this context the fixed binary record is available for all queries
in its scope, with m and the checked suffix still arbitrary. -/
def qualified : Context 8 := q.law :: r.selected

/-- G's remaining construction of the numbered instance from the
representation and restriction record in the adjacent levels. -/
def Top : Prop :=
  Proof (a.represented :: r.qualified q) (r.level.inst height)

theorem topOfRecord
    (make : q.Make r.selected) (time : q.Time r.selected) (domain : q.Domain r.selected)
    (decision : q.Decision r.selected) (forward : q.Forward r.selected)
    (reverse : q.Reverse r.selected)
    (unit : a.Unit (r.qualified q)) (trim : a.Trim (r.qualified q))
    (wf : a.WellFounded (r.qualified q)) (inc : a.Inclusion (r.qualified q))
    (inv : a.Invariant (r.qualified q)) (top : r.Top q a) :
    Proof r.selected (r.level.inst height) := by
  have record := q.qualify make time domain decision forward reverse
  have rep := a.represent (r.qualified q) unit trim wf inc inv
  have atTop : Proof (r.qualified q) (r.level.inst height) := (Proof.intro top).mp rep
  exact (Proof.intro atTop).mp record

end Lines.Reading

/-- The premise shapes and the conclusion are all in the same PA.
A, B, D, E, F and G are imported in the dependency closure. C's input
is a concrete finite tape with its check, named FixedProof. -/
theorem assembleAll (r : Reading) (q : Query 8) (a : Levels)
    (c : FixedProof) (d : Coordinates)
    (extend : r.plan.Extend) (zero : r.plan.Zero) (move : r.plan.Move)
    (tail : r.plan.Tail) (names : r.plan.Names) (initial : r.plan.Initial)
    (checks : Classify) (logic : r.Logical) (zf : r.ZF)
    (make : q.Make r.selected) (time : q.Time r.selected) (domain : q.Domain r.selected)
    (decision : q.Decision r.selected) (forward : q.Forward r.selected)
    (reverse : q.Reverse r.selected)
    (unit : a.Unit (r.qualified q)) (trim : a.Trim (r.qualified q))
    (wf : a.WellFounded (r.qualified q)) (inc : a.Inclusion (r.qualified q))
    (inv : a.Invariant (r.qualified q)) (top : r.Top q a)
    (down : r.Back) (bottom : r.Base) (mp : r.Apply) (gen : r.Generalize)
    (read : r.Read) :
    PA (.iff ltSentence (A.Outer.RFN ⟨translation Translate.ordinary, B.prfTE⟩)) := by
  have e := r.topOfRecord q a make time domain decision forward reverse unit trim wf inc inv top
  have matrix := r.readMatrix checks logic zf e down bottom mp gen read
  exact assemble r.plan c d extend zero move tail matrix names initial

end LTF.I
