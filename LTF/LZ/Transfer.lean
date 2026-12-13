import LTF.LZ.Recover

/-! A test on the full local context. The Lean variable p below is used
only to construct examples. The suffix and exclusion theorems apply
to arbitrary internal proof codes and arbitrary internal offsets. -/
namespace LTF.LZ.Terminal
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint (r)
open LTF.F.Internal

set_option maxRecDepth 4096

def inputs (u : I.Lines.Reading) (z : B.ZAx) (p : B.Tape) (c : B.Fm) : Context 5 :=
  [ (input z p c).lift.lift, u.plan.schedule.enough.lift, I.datum.trial, u.plan.schedule.tests ]

private theorem combine (u : I.Lines.Reading) (z : B.ZAx)
    (hit : Proof (ready u) (.imp (tailAt z) I.datum.hit))
    {p : B.Tape} {c : B.Fm} (ok : B.check (.te B.embedding) p c = true) :
    Proof (inputs u z p c) I.datum.hit := by
  apply I.consequence
  intro N _ _ ρ ctx
  let σ := fun i : Fin 3 => ρ i.succ.succ
  have e : ρ = ext (ρ 0) (ext (ρ 1) σ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  have read : sat ρ (input z p c).lift.lift := ctx _ (.head _)
  rw [e,sat_lift,sat_lift] at read
  have hd : ρ 2 = num (longer z p) := ((sat_and ..).mp read).1
  have acc : sat ρ I.datum.accepted.lift.lift := by
    rw [e,sat_lift,sat_lift]
    exact sound (accept z ok) σ read
  have rest : SatCtx ρ [u.plan.schedule.enough.lift, I.datum.trial, u.plan.schedule.tests] :=
    fun _ i => ctx _ (.tail _ i)
  have force := soundCtx hit ρ (rest.cons acc)
  rw [sat] at force
  apply force
  rw [tailAt,sat_ex]
  obtain ⟨j,hj⟩ := terminalIndex (M := N) z p
  refine ⟨j,(sat_suffix ..).mpr ?_⟩
  change Drops (ρ 2) j (num (tape z))
  rw [hd]
  exact hj

def exampleCtx := inputs r

/-- A finite derivation of the translated instance may end in any one
of the bad singletons. A ZF sequent would then force a bounded witness
at this very trial, without a hypothesis about the other trials. -/
theorem onExample (h : r.ZF) (z : B.ZAx) (bad : flag z.form = false)
    {p : B.Tape} {c : B.Fm} (ok : B.check (.te B.embedding) p c = true) :
    Proof (exampleCtx z p c) I.datum.hit :=
  combine r z (bound h z bad) ok

/-- External refutation test for the *full* criterion. The derivation
of onExample remains a PA proof. Standard soundness is used here only
to test it on a proposed assignment. -/
theorem refute (z : B.ZAx) (bad : flag z.form = false)
    {p : B.Tape} {c : B.Fm} (ok : B.check (.te B.embedding) p c = true)
    (ρ : Env 5) (ctx : Laver.Arith.Holds ρ (exampleCtx z p c)) (miss : ¬ I.datum.hit.eval ρ) :
    ¬ r.ZF :=
  fun h => miss (Proof.sound (onExample h z bad ok) ρ ctx)

/-- Pin down the trial-existence hypothesis of the standard test. -/
theorem trialAt (d : I.Coordinates) (lt : Laver.LT) (i : Nat) :
    ∃ z, D.Internal.Supply.trial.eval (push z (push i Laver.Arith.empty)) := by
  have h := Proof.sound (I.trials d) Laver.Arith.empty (by intro _ h; cases h)
  have ex : (Form.ex D.Internal.Supply.trial5).eval
      (push i (push 0 (push 0 (push 0 Laver.Arith.empty)))) :=
    h (ltSentence_correct.mpr lt) 0 0 0 i
  obtain ⟨z,hz⟩ := (Form.eval_ex ..).mp ex
  exact ⟨z,(D.Internal.Supply.trial5_eval _ _ _ _ _).mp hz⟩


#print axioms onExample
#print axioms trialAt
#print axioms refute
end LTF.LZ.Terminal
