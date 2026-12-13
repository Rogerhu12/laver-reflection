import LTF.LA2.Padded
import LTF.LA2.Suffix

namespace LTF.LA2.Pad
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint
open LTF.F.Internal

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M]

private def inputsFor (u : I.Lines.Reading) (p : B.Tape) (c : B.Fm) : Context 5 :=
  [(target p c).lift.lift, u.plan.schedule.enough.lift, I.datum.trial,
    u.plan.schedule.tests]

/-- The three local premises in their original order. -/
private def dataFor (u : I.Lines.Reading) : Form 6 :=
  .and u.plan.schedule.values (.and (I.datum.finalAt u.plan.schedule.diagram).lift
    I.datum.accepted.lift.lift.lift)

private def counterFor (u : I.Lines.Reading) : Form 7 :=
  .and (broken u.truth) (dataFor u).lift

private theorem build (u : I.Lines.Reading)
    (list : Proof [] (.all (.all (.imp (I.datum.finalAt u.plan.schedule.diagram)
      (.ex u.plan.schedule.values)))))
    (test : Proof [] (.imp endsInRefl ((broken u.truth).inst (.num tape))))
    {p : B.Tape} {c : B.Fm} (ok : B.check (.te B.embedding) p c = true) :
    Proof (inputsFor u p c) (.imp (.neg I.datum.hit) (.ex (.ex (counterFor u)))) := by
  apply I.consequence
  intro N o a ρ g
  let σ := fun j : Fin 3 => ρ j.succ.succ
  have e : ρ = ext (ρ 0) (ext (ρ 1) σ) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  have h : sat ρ (target p c).lift.lift := g _ (.head _)
  rw [e,sat_lift,sat_lift] at h
  have acc : sat ρ I.datum.accepted.lift.lift := by
    rw [e,sat_lift,sat_lift]
    exact sound (accepts ok) σ h
  rw [sat,sat,sat_ex]
  intro miss
  have final : sat ρ (I.datum.finalAt u.plan.schedule.diagram) :=
    (sat_and ..).mpr ⟨g _ (.tail _ (.head _)),(sat_and ..).mpr
      ⟨(sat_and ..).mpr ⟨g _ (.tail _ (.tail _ (.head _))),miss⟩,
        g _ (.tail _ (.tail _ (.tail _ (.head _))))⟩⟩
  have values : sat ρ (.ex u.plan.schedule.values) := by
    rw [e] at final ⊢
    exact sound list σ (ρ 1) (ρ 0) final
  obtain ⟨z,hz⟩ := (sat_ex ..).mp values
  have data : sat (ext z ρ) (dataFor u) :=
    (sat_and ..).mpr ⟨hz,(sat_and ..).mpr ⟨(sat_lift ..).mpr final,(sat_lift ..).mpr acc⟩⟩
  refine ⟨z,(sat_ex ..).mpr ⟨num tape,(sat_and ..).mpr ⟨?_,(sat_lift ..).mpr data⟩⟩⟩
  apply (sat_inst (ext z ρ) (.num tape) (broken u.truth)).mp
  apply (show sat (ext z ρ) endsInRefl → sat (ext z ρ) ((broken u.truth).inst (.num tape))
    from sound test _)
  rw [endsInRefl,sat_inst,I.Lines.suffix,sat_ex]
  obtain ⟨j,hj⟩ := atEnd (M := N) p
  have hd : ρ 2 = num (extend p) := targetTape p c σ h
  refine ⟨j,(sat_suffix ..).mpr ?_⟩
  change Drops (ρ 2) j (num tape)
  rw [hd]
  exact hj

private theorem forbids (u : I.Lines.Reading) (logic : u.Logical) : Proof [] (.neg (.ex (.ex (counterFor u)))) := by
  apply I.consequence
  intro N o a ρ _
  rw [sat,sat_ex]
  rintro ⟨z,ht⟩
  obtain ⟨t,h⟩ := (sat_ex ..).mp ht
  rw [counterFor,sat_and,broken,sat_and,sat_and,sat_lift,dataFor,sat_and,sat_and] at h
  obtain ⟨⟨prior,head,bad⟩,values,final,acc⟩ := h
  have nil : SatCtx (ext z ρ) [] := by simp [SatCtx]
  have ctx : SatCtx (ext z ρ) u.plan.localCtx := ((nil.cons acc).cons final).cons values
  have active : SatCtx (ext t (ext z ρ)) u.context := ((raise_iff _).mpr ctx).cons prior
  exact bad (soundCtx logic _ active head)

def inputs := inputsFor r
def localData := dataFor r
def counter := counterFor r

/-- Any failing grouped trial for this padded proof gives an actual
counterexample at its own z and an explicit suffix of its own d. -/
theorem obstruct {p : B.Tape} {c : B.Fm} (ok : B.check (.te B.embedding) p c = true) :
    Proof (inputs p c) (.imp (.neg I.datum.hit) (.ex (.ex counter))) :=
  build r (Valuation.readList I.datum r.plan.schedule.item r.plan.test I.pieces)
    terminalFailure ok

theorem ruleForbids (logic : r.Logical) : Proof [] (.neg (.ex (.ex counter))) :=
  forbids r logic

/-- For the padded proof the logical rule forces a bounded witness. -/
theorem hit {p : B.Tape} {c : B.Fm} (ok : B.check (.te B.embedding) p c = true)
    (logic : r.Logical) : Proof (inputs p c) I.datum.hit :=
  .reductio (q := .ex (.ex counter)) (((obstruct ok).more _).mp (.here _ _))
    ((ruleForbids logic).weak (by intro _ h; cases h))

/-- A model-level test of the whole proposed sequent. No restriction on
the five ambient entries beyond the specified input conditions is added. -/
theorem refutation {p : B.Tape} {c : B.Fm} (ok : B.check (.te B.embedding) p c = true)
    (ρ : Fin 5 → M) (g : SatCtx ρ (inputs p c)) (miss : ¬ sat ρ I.datum.hit) :
    ¬ r.Logical :=
  fun logic => miss (soundCtx (hit ok logic) ρ g)

#print axioms refutation
#print axioms accepts
#print axioms obstruct
#print axioms hit
end LTF.LA2.Pad
