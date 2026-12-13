import LTF.LA2.Suffix

/-! Put the unused equality axiom at the oldest end of an arbitrary
checked finite tape. Keep the arithmetic input, its translation, the
trial and the grouped tests in PA. No claim about externally enumerating
all internally accepted tapes is involved. -/
namespace LTF.LA2.Pad
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint
open LTF.F.Internal

set_option maxRecDepth 4096

def extend (p : B.Tape) := B.tapeCode (p ++ line)

theorem check {p : B.Tape} {c : B.Fm}
    (h : B.check (.te B.embedding) p c = true) :
    B.Prf_TE (extend p) c.code = true := by
  have head : B.check (.te B.embedding) line (.eq 0 0) = true :=
    B.single_correct (o := .refl 0) rfl
  exact B.Prf_iff.mpr ⟨_,c,rfl,rfl,B.check_append h (B.check_iff.mp head).1⟩

variable {M : Type} [Ops M] [IsPA M]

theorem atEnd (p : B.Tape) :
    ∃ j : M, Drops (num (extend p)) j (num tape) := by
  induction p with
  | nil => exact ⟨_,drops_start _⟩
  | cons l p ih =>
    obtain ⟨j,hj⟩ := ih
    have e : (num (extend (l :: p)) : M) = pair (num l.code) (num (extend p)) :=
      B.HeadCheck.numCons l.code (extend p)
    rw [e]
    exact ⟨_,drops_next _ hj⟩

/-- d,a,b. Retain the actual instance and translation graphs. -/
def target (p : B.Tape) (c : B.Fm) : Form 3 :=
  .and (.eq (.var 0) (.num (extend p))) (.and I.datum.shape
    (.ex (.and (A.Outer.instanceGraph (.var 3) (.var 2) (.var 0))
      (A.Outer.bin I.fixedBackend.translate (.var 0) (.num c.code)))))

theorem accepts {p : B.Tape} {c : B.Fm} (ok : B.check (.te B.embedding) p c = true) :
    Proof [] (.imp (target p c) I.datum.accepted) := by
  apply I.consequence
  intro N o a ρ _
  rw [sat,target,sat_and,sat,sat_and,sat_ex]
  rintro ⟨hd,shape,u,hu⟩
  have cert : Proof ([] : Context 3) (B.prfAt (.num (extend p)) (.num c.code)) :=
    B.prf_num (check ok)
  have hc := (I.Lines.prf ..).mp (sound cert ρ)
  apply (sat_and ..).mpr
  refine ⟨shape,?_⟩
  change sat ρ (A.Outer.checked I.fixedBackend (.var 2) (.var 1) (.var 0))
  simp only [A.Outer.checked,A.Outer.instanceGraph,sat_ex,sat_and,I.Lines.ternary,
    I.Lines.binary,val_lift,val] at hu ⊢
  refine ⟨u,num c.code,hu.1,hu.2,?_⟩
  change ρ 0 = num (extend p) at hd
  rw [hd]
  exact hc

private theorem list :
    Proof [] (.all (.all (.imp (I.datum.finalAt r.plan.schedule.diagram)
      (.ex r.plan.schedule.values)))) :=
  Valuation.readList I.datum r.plan.schedule.item r.plan.test I.pieces

def inputs (p : B.Tape) (c : B.Fm) : Context 5 :=
  [(target p c).lift.lift, r.plan.schedule.enough.lift, I.datum.trial,
    r.plan.schedule.tests]

/-- The three local premises in their original order. -/
def localData : Form 6 :=
  .and r.plan.schedule.values (.and (I.datum.finalAt r.plan.schedule.diagram).lift
    I.datum.accepted.lift.lift.lift)

def counter : Form 7 := .and failure localData.lift

/-- Any failing grouped trial for this padded proof gives an actual
counterexample at its own z and an explicit suffix of its own d. -/
theorem obstruct {p : B.Tape} {c : B.Fm} (ok : B.check (.te B.embedding) p c = true) :
    Proof (inputs p c) (.imp (.neg I.datum.hit) (.ex (.ex counter))) := by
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
  have final : sat ρ (I.datum.finalAt r.plan.schedule.diagram) :=
    (sat_and ..).mpr ⟨g _ (.tail _ (.head _)),(sat_and ..).mpr
      ⟨(sat_and ..).mpr ⟨g _ (.tail _ (.tail _ (.head _))),miss⟩,
        g _ (.tail _ (.tail _ (.tail _ (.head _))))⟩⟩
  have values : sat ρ (.ex r.plan.schedule.values) := by
    rw [e] at final ⊢
    exact sound list σ (ρ 1) (ρ 0) final
  obtain ⟨z,hz⟩ := (sat_ex ..).mp values
  have data : sat (ext z ρ) localData :=
    (sat_and ..).mpr ⟨hz,(sat_and ..).mpr ⟨(sat_lift ..).mpr final,(sat_lift ..).mpr acc⟩⟩
  refine ⟨z,(sat_ex ..).mpr ⟨num tape,(sat_and ..).mpr ⟨?_,(sat_lift ..).mpr data⟩⟩⟩
  apply (sat_inst (ext z ρ) (.num tape) failure).mp
  apply (show sat (ext z ρ) endsInRefl → sat (ext z ρ) (failure.inst (.num tape))
    from sound terminalFailure _)
  rw [endsInRefl,sat_inst,I.Lines.suffix,sat_ex]
  obtain ⟨j,hj⟩ := atEnd (M := N) p
  have hd : ρ 2 = num (extend p) := ((sat_and ..).mp h).1
  refine ⟨j,(sat_suffix ..).mpr ?_⟩
  change Drops (ρ 2) j (num tape)
  rw [hd]
  exact hj

theorem ruleForbids (logic : r.Logical) : Proof [] (.neg (.ex (.ex counter))) := by
  apply I.consequence
  intro N o a ρ _
  rw [sat,sat_ex]
  rintro ⟨z,ht⟩
  obtain ⟨t,h⟩ := (sat_ex ..).mp ht
  rw [counter,sat_and,failure,broken,sat_and,sat_and,sat_lift,localData,sat_and,sat_and] at h
  obtain ⟨⟨prior,head,bad⟩,values,final,acc⟩ := h
  have nil : SatCtx (ext z ρ) [] := by simp [SatCtx]
  have ctx : SatCtx (ext z ρ) r.plan.localCtx := ((nil.cons acc).cons final).cons values
  have active : SatCtx (ext t (ext z ρ)) r.context := ((raise_iff _).mpr ctx).cons prior
  exact bad (soundCtx logic _ active head)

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
