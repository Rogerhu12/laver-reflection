import LTF.F.Three

/-! Trace correctness by induction inside PA. All extra slots, including
the trial, list and parameter index, stay free during induction. -/
namespace LTF.F.Internal.Trace
open Laver.Arith

variable {n m k : Nat} {Γ : Context n}

def compose (s : Sub n m) (t : Sub m k) : Sub n k := fun i => (s i).sub t

theorem under (t : Sub m k) (x : Term m) :
    x.lift.sub t.up = (x.sub t).lift := by
  induction x <;> simp_all [Term.lift, Term.sub, Sub.up]

theorem composeUp (s : Sub n m) (t : Sub m k) :
    compose s.up t.up = (compose s t).up := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact under t (s j)

theorem termTwice (a : Term n) (s : Sub n m) (t : Sub m k) :
    (a.sub s).sub t = a.sub (compose s t) := by
  induction a <;> simp_all [Term.sub, compose]

theorem twice (a : Form n) (s : Sub n m) (t : Sub m k) :
    (a.sub s).sub t = a.sub (compose s t) := by
  induction a generalizing m k <;> simp_all [Form.sub, termTwice, composeUp]

/-- Slot 0 is the recorded value and slot 1 is the position in a
successor chain. Move both forward, leaving all other slots fixed. -/
def advance (n : Nat) : Sub (n+2) (n+2) :=
  Fin.cases (Laver.Arith.next (.var 0)) (fun i => (succSub n i).lift)

def diag (cell : Form (n+2)) : Form (n+1) := cell.inst (.var 0)

theorem commute (cell : Form (n+2)) :
    (cell.sub (advance n)).inst (.var 0) = (diag cell).sub (succSub n) := by
  unfold diag Form.inst
  rw [twice, twice]
  apply congrArg (fun s => cell.sub s)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j <;> rfl

structure Chain (n : Nat) where
  valid : Form (n+1)
  cell : Form (n+2)

namespace Chain
variable (C : Chain n)

def correct := Form.imp C.valid (diag C.cell)
def base := (diag C.cell).inst (.num 0)
def down := Form.all (.imp (C.valid.sub (succSub n)) C.valid)
def succ := Form.all (.imp (C.valid.sub (succSub n))
    (.all (.imp C.cell (C.cell.sub (advance n)))))

/-- No functionality or totality premise for the chain. Start with a
zero entry, and carry an arbitrary old value through one successor.
The instantiated invariant then supplies the position as actual value. -/
theorem inductionPA (z : Proof Γ C.base) (downward : Proof Γ C.down)
    (move : Proof Γ C.succ) : Proof Γ (.all C.correct) := by
  have start : Proof Γ (C.correct.inst (.num 0)) :=
    .intro (z.more _)
  refine ((Proof.base (.induction C.correct)).mp start).mp ?_
  apply Proof.gen
  let cut := C.valid.sub (succSub n)
  have rule : Proof (cut :: raiseCtx Γ)
      (.all (.imp C.cell (C.cell.sub (advance n)))) :=
    (move.fresh.more cut).mp (.here _ _)
  have instantiated := rule.spec (.var 0)
  change Proof (cut :: raiseCtx Γ) (.imp (diag C.cell) ((C.cell.sub (advance n)).inst (.var 0))) at instantiated
  rw [commute] at instantiated
  apply Proof.intro
  change Proof (C.correct :: raiseCtx Γ) (.imp cut ((diag C.cell).sub (succSub n)))
  apply Proof.intro
  have old := ((downward.fresh.more C.correct).more cut).mp (.here _ _)
  have d : Proof (cut :: C.correct :: raiseCtx Γ) (diag C.cell) :=
    ((Proof.here C.correct _).more cut).mp old
  refine Proof.mp ?_ d
  apply instantiated.weak
  intro a ha
  rcases List.mem_cons.mp ha with eq | mem
  · exact List.mem_cons.mpr (.inl eq)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)

theorem atTerm (z : Proof Γ C.base) (downward : Proof Γ C.down)
    (move : Proof Γ C.succ) (a : Term n) (present : Proof Γ (C.valid.inst a)) :
    Proof Γ ((diag C.cell).inst a) :=
  ((C.inductionPA z downward move).spec a).mp present

end Chain

/-- The parameter index is bound after the realization and list.
Every chain may have a different final position. -/
theorem allParameters (C : Chain (n+1)) (a : Term (n+1))
    (z : Proof Γ (.all C.base)) (down : Proof Γ (.all C.down))
    (move : Proof Γ (.all C.succ)) (present : Proof Γ (.all (C.valid.inst a))) :
    Proof Γ (.all ((diag C.cell).inst a)) :=
  .gen (C.atTerm z.fresh down.fresh move.fresh a present.fresh)

/-- The PA context inside a triple reading, including the common
realization and current list. One more slot is the parameter index. -/
def valueCtx (D : Triple) (X : Triple.Diagram) : Context 6 :=
  X.values :: (D.finalAt X).lift :: raiseCtx (raiseCtx (raiseCtx D.counter))

theorem atValue (D : Triple) (X : Triple.Diagram) (C : Chain 7)
    (z : Proof (valueCtx D X) (.all C.base))
    (down : Proof (valueCtx D X) (.all C.down))
    (move : Proof (valueCtx D X) (.all C.succ)) :
    Proof D.counter (D.atValue X (.all (.all C.correct))) := by
  apply Proof.gen
  apply Proof.gen
  apply Proof.gen
  apply Proof.intro
  apply Proof.intro
  exact .gen (C.inductionPA z.fresh down.fresh move.fresh)

#check atValue
#print axioms atValue
#check Chain.inductionPA
#check allParameters
#print axioms commute
#print axioms Chain.inductionPA
#print axioms allParameters
end LTF.F.Internal.Trace
