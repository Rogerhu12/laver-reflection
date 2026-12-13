import LTF.LZ.Terminal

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
  intro N _ _ ρ ctx tail miss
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
  intro N _ _ σ ctx last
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
  exact soundCtx (excludes h z bad) _ localData tail

def longer (z : B.ZAx) (p : B.Tape) := B.tapeCode (p ++ singleton z)

theorem preserve (z : B.ZAx) {p : B.Tape} {c : B.Fm}
    (h : B.check (.te B.embedding) p c = true) :
    B.Prf_TE (longer z p) c.code = true := by
  have step : B.check (.te B.embedding) (singleton z) z.form = true :=
    B.single_correct (o := .zf z) rfl
  exact B.Prf_iff.mpr ⟨_,c,rfl,rfl,B.check_append h (B.check_iff.mp step).1⟩

private theorem terminalIndex {M : Type} [Ops M] [IsPA M] (z : B.ZAx) (p : B.Tape) :
    ∃ j : M, Drops (num (longer z p)) j (num (tape z)) := by
  induction p with
  | nil => exact ⟨_,drops_start _⟩
  | cons a p ih =>
    obtain ⟨i,hi⟩ := ih
    have e : (num (longer z (a :: p)) : M) = pair (num a.code) (num (longer z p)) :=
      B.HeadCheck.numCons a.code (longer z p)
    rw [e]
    exact ⟨_,drops_next _ hi⟩

def exampleCtx (z : B.ZAx) (p : B.Tape) (c : B.Fm) : Context 5 :=
  [ .eq (.var 2) (.num (longer z p)), I.datum.shape.lift.lift,
    .ex (.and (A.Outer.instanceGraph (.var 5) (.var 4) (.var 0))
      (A.Outer.bin I.fixedBackend.translate (.var 0) (.num c.code))),
    r.plan.schedule.enough.lift, I.datum.trial, r.plan.schedule.tests ]

/-- A finite derivation of the translated instance may end in any one
of the bad singletons. A ZF sequent would then force a bounded witness
at this very trial, without a hypothesis about the other trials. -/
theorem onExample (h : r.ZF) (z : B.ZAx) (bad : flag z.form = false)
    {p : B.Tape} {c : B.Fm} (ok : B.check (.te B.embedding) p c = true) :
    Proof (exampleCtx z p c) I.datum.hit := by
  apply I.consequence
  intro N _ _ ρ ctx
  have hd : ρ 2 = num (longer z p) := ctx _ (.head _)
  have hx : sat ρ (.ex (.and (A.Outer.instanceGraph (.var 5) (.var 4) (.var 0))
      (A.Outer.bin I.fixedBackend.translate (.var 0) (.num c.code)))) :=
    ctx _ (.tail _ (.tail _ (.head _)))
  have acc : sat ρ I.datum.accepted.lift.lift := by
    have hs : sat ρ I.datum.shape.lift.lift := ctx _ (.tail _ (.head _))
    rw [Form.lift,sat_sub,Form.lift,sat_sub] at hs ⊢
    refine (sat_and ..).mpr ⟨hs,?_⟩
    let σ := fun i : Fin 3 => ρ i.succ.succ
    change sat σ (A.Outer.checked I.fixedBackend (.var 2) (.var 1) (.var 0))
    have chk : Proof ([] : Context 5) (B.prfAt (.num (longer z p)) (.num c.code)) :=
      B.prf_num (preserve z ok)
    have cert := (I.Lines.prf ..).mp (sound chk ρ)
    simp only [A.Outer.checked,A.Outer.instanceGraph,sat_ex,sat_and,I.Lines.ternary,
      I.Lines.binary,val_lift,val] at hx ⊢
    obtain ⟨u,h1,h2⟩ := hx
    refine ⟨u,num c.code,h1,h2,?_⟩
    change sat (ext (ρ 2) (ext (num c.code) Fin.elim0)) B.prfTE
    rw [hd]
    exact cert
  have rest : SatCtx ρ [r.plan.schedule.enough.lift, I.datum.trial, r.plan.schedule.tests] :=
    fun _ i => ctx _ (.tail _ (.tail _ (.tail _ i)))
  apply soundCtx (bound h z bad) ρ (rest.cons acc)
  rw [tailAt,sat_ex]
  obtain ⟨j,hj⟩ := terminalIndex (M := N) z p
  refine ⟨j,(sat_suffix ..).mpr ?_⟩
  change Drops (ρ 2) j (num (tape z))
  rw [hd]
  exact hj

#print axioms bound
#print axioms onExample
end LTF.LZ.Terminal
