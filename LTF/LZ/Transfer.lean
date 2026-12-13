import LTF.LZ.Padding

/-! A test on the full local context. The Lean variable p below is used
only to construct examples. The suffix and exclusion theorems apply
to arbitrary internal proof codes and arbitrary internal offsets. -/
namespace LTF.LZ.Terminal
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint (r)
open LTF.F.Internal

set_option maxRecDepth 4096

def finishes (z : B.ZAx) : Form 5 :=
  .ex (.and r.plan.schedule.values (oldest z))

def ready : Context 5 :=
  [I.datum.accepted.lift.lift, r.plan.schedule.enough.lift,
    I.datum.trial, r.plan.schedule.tests]

/-- The projection to the chosen suffix does not use the value of the
numeric list, so the same formula works for every possible list. -/
def tailAt (z : B.ZAx) : Form 5 :=
  .ex (A.Outer.suffix (.var 3) (.var 0) (.num (tape z)))

private theorem findList :
    Proof [] (.all (.all (.imp (I.datum.finalAt r.plan.schedule.diagram)
      (.ex r.plan.schedule.values)))) :=
  Valuation.readList I.datum r.plan.schedule.item r.plan.test I.pieces

theorem recover (z : B.ZAx) : Proof ready
    (.imp (tailAt z) (.imp (.neg I.datum.hit) (finishes z))) := by
  apply I.consequence
  intro N _ _ ρ ctx
  rw [sat]
  intro tail
  rw [sat]
  intro miss
  have final : sat ρ (I.datum.finalAt r.plan.schedule.diagram) :=
    (sat_and ..).mpr ⟨ctx _ (.tail _ (.head _)),(sat_and ..).mpr
      ⟨(sat_and ..).mpr ⟨ctx _ (.tail _ (.tail _ (.head _))),miss⟩,
        ctx _ (.tail _ (.tail _ (.tail _ (.head _))))⟩⟩
  have got : sat ρ (.ex r.plan.schedule.values) := by
    let σ := fun i : Fin 3 => ρ i.succ.succ
    have e : ρ = ext (ρ 0) (ext (ρ 1) σ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
    rw [e] at final ⊢
    exact sound findList σ (ρ 1) (ρ 0) final
  obtain ⟨v,hv⟩ := (sat_ex ..).mp got
  refine (sat_ex ..).mpr ⟨v,(sat_and ..).mpr ⟨hv,?_⟩⟩
  change sat ρ (tailAt z) at tail
  rw [tailAt,sat_ex] at tail
  rw [oldest,sat_inst,I.Lines.suffix,sat_ex]
  obtain ⟨j,hj⟩ := tail
  exact ⟨j,(sat_suffix ..).mpr ((sat_suffix ..).mp hj)⟩

theorem bound (h : r.ZF) (z : B.ZAx) (bad : flag z.form = false) :
    Proof ready (.imp (tailAt z) I.datum.hit) := by
  apply I.consequence
  intro N _ _ σ ctx
  rw [sat]
  intro last
  apply Classical.byContradiction
  intro miss
  obtain ⟨v,hv⟩ := (sat_ex ..).mp (soundCtx (recover z) σ ctx last miss)
  obtain ⟨valList,tail⟩ := (sat_and ..).mp hv
  have final : sat σ (I.datum.finalAt r.plan.schedule.diagram) :=
    (sat_and ..).mpr ⟨ctx _ (.tail _ (.head _)),(sat_and ..).mpr
      ⟨(sat_and ..).mpr ⟨ctx _ (.tail _ (.tail _ (.head _))),miss⟩,
        ctx _ (.tail _ (.tail _ (.tail _ (.head _))))⟩⟩
  have acc : sat σ I.datum.accepted.lift.lift := ctx _ (.head _)
  have nil : SatCtx (ext v σ) [] := by simp [SatCtx]
  have localData : SatCtx (ext v σ) r.plan.localCtx :=
    ((nil.cons ((sat_lift ..).mpr acc)).cons ((sat_lift ..).mpr final)).cons valList
  have impossible := soundCtx (excludes h z bad) _ localData
  rw [sat] at impossible
  exact impossible tail

def exampleCtx (z : B.ZAx) (p : B.Tape) (c : B.Fm) : Context 5 :=
  [ (input z p c).lift.lift, r.plan.schedule.enough.lift, I.datum.trial, r.plan.schedule.tests ]

/-- A finite derivation of the translated instance may end in any one
of the bad singletons. A ZF sequent would then force a bounded witness
at this very trial, without a hypothesis about the other trials. -/
theorem onExample (h : r.ZF) (z : B.ZAx) (bad : flag z.form = false)
    {p : B.Tape} {c : B.Fm} (ok : B.check (.te B.embedding) p c = true) :
    Proof (exampleCtx z p c) I.datum.hit := by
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
  have rest : SatCtx ρ [r.plan.schedule.enough.lift, I.datum.trial, r.plan.schedule.tests] :=
    fun _ i => ctx _ (.tail _ i)
  have force := soundCtx (bound h z bad) ρ (rest.cons acc)
  rw [sat] at force
  apply force
  rw [tailAt,sat_ex]
  obtain ⟨j,hj⟩ := terminalIndex (M := N) z p
  refine ⟨j,(sat_suffix ..).mpr ?_⟩
  change Drops (ρ 2) j (num (tape z))
  rw [hd]
  exact hj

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


#print axioms bound
#print axioms onExample
#print axioms trialAt
#print axioms refute
end LTF.LZ.Terminal
