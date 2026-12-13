import LTF.E.Record
import LTF.D.Bind

/-! Object-language interface for the finite binary record. The two
queries refer to different times. Inputs to the guard use the synchronized
first argument at k+1. The membership test uses both extended arguments
at the answer column. -/
namespace LTF.I
open Laver.Arith

/-- Each query in scope compares a specified pair of readings. Neither
the scope nor the two costs may depend on the choice of the record.

* `record` has slot Z.
* `scope` and `low` have slots y,x,k.
* `fullAt` has slots time,Z and checks qualification there.
* `inRange` has slots y,x,k,Z.
* The last four predicates have slots time,y,x,k,Z. They report the
  input gate, the two guard signs and membership, respectively.

The n ambient parameters follow these slots in all cases. -/
structure Query (n : Nat) where
  depth : Term n
  len : Term n
  record : Form (n+1)
  scope : Form (n+3)
  low : Form (n+3)
  fullAt : Form (n+2)
  inRange : Form (n+4)
  gateAt : Form (n+5)
  guardAt : Form (n+5)
  oppositeAt : Form (n+5)
  readAt : Form (n+5)

namespace Query
open Term (num add mul var)
variable {n : Nat}

def distance (g : Term n) := mul (num 8) (add (mul (num 2) g) (num 2))

def answerIndex (k g : Term n) := add (add (add k (num 1)) (distance g)) (num 2)

def lastIndex (k g : Term n) :=
  add (add (add (add k (num 1)) (distance g)) (num 3)) (add g (num 2))

def qualifiedIndex (k g : Term n) := add (lastIndex k g) (num 2)

theorem distance_eval (ρ : Env n) (g : Term n) :
    (distance g).eval ρ = E.distance (g.eval ρ) := rfl

theorem answerIndex_eval (ρ : Env n) (k g : Term n) :
    (answerIndex k g).eval ρ = E.answerIndex (k.eval ρ) (g.eval ρ) := rfl

theorem lastIndex_eval (ρ : Env n) (k g : Term n) :
    (lastIndex k g).eval ρ = E.lastIndex (k.eval ρ) (g.eval ρ) := rfl

theorem qualifiedIndex_eval (ρ : Env n) (k g : Term n) :
    (qualifiedIndex k g).eval ρ = E.qualifiedIndex (k.eval ρ) (g.eval ρ) := rfl

variable (q : Query n)

/-- The new slot is after both arguments and the query time. -/
def insertRecord (p : Form (n+3)) : Form (n+4) := p.sub (Sub.shift n).up.up.up

def limits : Form (n+4) :=
  let g := q.depth.lift.lift.lift.lift
  .and (.neg (.lt (var 2) (qualifiedIndex (num 2) g)))
    (.neg (.lt q.len.lift.lift.lift.lift (lastIndex (var 2) g)))

def answer : Term (n+4) := answerIndex (var 2) q.depth.lift.lift.lift.lift

def qualified : Form (n+4) :=
  q.fullAt.sub (Fin.cases q.answer (fun i => (var i).lift.lift.lift))

def inputs : Form (n+4) :=
  .and (insertRecord q.low) (.and q.inRange (q.gateAt.inst (Laver.Arith.next (var 2))))

def guard : Form (n+4) := q.guardAt.inst (Laver.Arith.next (var 2))
def opposite : Form (n+4) := q.oppositeAt.inst (Laver.Arith.next (var 2))
def read : Form (n+4) := q.readAt.inst q.answer

/-- No conclusion about readings outside the intended domain. -/
def law : Form n :=
  .ex (.and q.record
    (.all (.all (.all (.imp (insertRecord q.scope) (.iff q.read q.guard))))))

theorem law_eval (ρ : Env n) :
    q.law.eval ρ ↔ ∃ z, q.record.eval (push z ρ) ∧
      ∀ k x y, q.scope.eval (push y (push x (push k ρ))) →
        let τ := push y (push x (push k (push z ρ)))
        (q.readAt.eval (push (E.answerIndex k (q.depth.eval ρ)) τ) ↔
          q.guardAt.eval (push (k+1) τ)) := by
  simp only [law, Form.eval_ex, Form.eval_and, Form.eval, insertRecord,
    Form.eval_sub, Sub.pull_up, Sub.pull_shift, Form.iff, read, guard, Form.eval_inst,
    answer, answerIndex_eval, Term.eval_lift, Laver.Arith.next, Term.eval, ← iff_iff_implies_and_implies]
  <;> rfl

theorem limits_eval (ρ : Env n) (z k x y : Nat) :
    q.limits.eval (push y (push x (push k (push z ρ)))) ↔
    E.qualifiedIndex 2 (q.depth.eval ρ) ≤ k ∧ E.lastIndex k (q.depth.eval ρ) ≤ q.len.eval ρ := by
  simp only [limits, Form.eval_and, Form.eval, qualifiedIndex_eval, lastIndex_eval,
    Term.eval_lift, Term.eval, Nat.not_lt]
  <;> rfl

theorem qualified_eval (ρ : Env n) (z k x y : Nat) :
    q.qualified.eval (push y (push x (push k (push z ρ)))) ↔
      q.fullAt.eval (push (E.answerIndex k (q.depth.eval ρ)) (push z ρ)) := by
  rw [qualified, Form.eval_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => q.fullAt.eval σ)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Sub.pull, Fin.cases_zero, answer, answerIndex_eval, Term.eval_lift]
    rfl
  · simp only [Sub.pull, Fin.cases_succ, Term.eval_lift, Term.eval]
    rfl

/-- The record has been fixed before all three universal introductions. -/
def queryCtx (Γ : Context n) : Context (n+4) :=
  insertRecord q.scope ::
    raiseCtx (raiseCtx (raiseCtx (q.record :: raiseCtx Γ)))

def timed (Γ : Context n) : Context (n+4) :=
  .and q.limits q.qualified :: q.queryCtx Γ

def ready (Γ : Context n) : Context (n+4) := q.inputs :: q.timed Γ

/-- The data at this point must not require any particular query. -/
def Make (Γ : Context n) : Prop := Proof Γ (.ex q.record)

/-- The full segment, including the part after the reading, must fit.
Qualification is required at the answer column. -/
def Time (Γ : Context n) : Prop :=
  Proof (q.queryCtx Γ) (.and q.limits q.qualified)

/-- The low-input tests, range and synchronized gate all hold. -/
def Domain (Γ : Context n) : Prop := Proof (q.timed Γ) q.inputs

/-- On these inputs failure of the positive test gives the opposite sign. -/
def Decision (Γ : Context n) : Prop :=
  Proof (q.ready Γ) (.imp (.neg q.guard) q.opposite)

/-- A positive guard clashes with a failed membership test at the answer. -/
def Forward (Γ : Context n) : Prop :=
  Proof (q.guard :: q.ready Γ) (.neg (.neg q.read))

/-- A membership reading clashes with the opposite guard. -/
def Reverse (Γ : Context n) : Prop :=
  Proof (q.read :: q.ready Γ) (.neg q.opposite)

variable {Γ : Context n}

theorem compare (decision : q.Decision Γ) (forward : q.Forward Γ) (reverse : q.Reverse Γ) :
    Proof (q.ready Γ) (.iff q.read q.guard) := by
  have fromRead : Proof (q.ready Γ) (.imp q.read q.guard) := by
    apply Proof.intro
    apply Proof.reductio (q := q.opposite)
    · exact ((decision.more q.read).more _).mp (.here _ _)
    · exact reverse.more _
  have fromGuard : Proof (q.ready Γ) (.imp q.guard q.read) :=
    .intro (.reductio (q := .neg q.read) (.here _ _) (forward.more _))
  exact .pair fromRead fromGuard

theorem qualify (make : q.Make Γ) (time : q.Time Γ) (domain : q.Domain Γ)
    (decision : q.Decision Γ) (forward : q.Forward Γ) (reverse : q.Reverse Γ) :
    Proof Γ q.law := by
  let result := Form.iff q.read q.guard
  have atTime : Proof (q.timed Γ) result :=
    (Proof.intro (q.compare decision forward reverse)).mp domain
  have atPair : Proof (q.queryCtx Γ) result :=
    (Proof.intro atTime).mp time
  let replies := Form.all (.all (.all (.imp (insertRecord q.scope) result)))
  have allPairs : Proof (q.record :: raiseCtx Γ) replies :=
    .gen (.gen (.gen (.intro atPair)))
  have both : Proof (q.record :: raiseCtx Γ) (.and q.record replies) :=
    .pair (.here _ _) allPairs
  exact .exE make (D.Internal.repack both)

end Query
end LTF.I
