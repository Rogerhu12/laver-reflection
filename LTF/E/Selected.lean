import LTF.E.MakeTrial
import LTF.E.TrialInput
import LTF.E.FullAt

/-! Project the actual trial without any rule for a proof line.
The tag, active check, induction hypothesis, valuation, acceptance,
length, failure and selected tests may be arbitrary formulas. -/
namespace LTF.E.Coded
open Laver.Arith
open LTF.D.Internal.Supply (trial5)
open LTF.I

variable (tag : Form 8) (active prior : Form 7) (values accepted : Form 6)
  (enough : Form 4) (failure tests : Form 5)

def selection : Context 8 :=
  let finalAt := Form.and enough.lift (.and (.and trial5 failure) tests)
  tag :: raiseCtx (active :: prior :: raiseCtx [values,finalAt.lift,accepted])

set_option maxRecDepth 4096 in
theorem selectedTrial :
    Proof (selection tag active prior values accepted enough failure tests)
      trial5.lift.lift.lift := by
  let f := Form.and enough.lift (.and (.and trial5 failure) tests)
  have g : Proof [values,f.lift,accepted] f.lift := (Proof.here _ _).more _
  have t : Proof [values,f.lift,accepted] trial5.lift := g.snd.fst.fst
  exact (A.Outer.wk (((A.Outer.wk t).more prior).more active)).more tag

theorem makeSelected :
    restriction.Make (selection tag active prior values accepted enough failure tests) :=
  makeTrial (selectedTrial tag active prior values accepted enough failure tests)

/-- This second statement uses standard satisfaction. It does not
supply a derivation of the whole comparison law. -/
theorem selectedLaw (ρ : Env 8)
    (h : Holds ρ (selection tag active prior values accepted enough failure tests)) :
    restriction.law.eval ρ :=
  trialLaw ρ ((selectedTrial tag active prior values accepted enough failure tests).sound ρ h)

end LTF.E.Coded
