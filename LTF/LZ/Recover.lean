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

def finishes (u : I.Lines.Reading) (z : B.ZAx) : Form 5 :=
  .ex (.and u.plan.schedule.values (oldest z))

def ready (u : I.Lines.Reading) : Context 5 :=
  [I.datum.accepted.lift.lift, u.plan.schedule.enough.lift,
    I.datum.trial, u.plan.schedule.tests]

/-- The projection to the chosen suffix does not use the value of the
numeric list, so the same formula works for every possible list. -/
def tailAt (z : B.ZAx) : Form 5 :=
  .ex (A.Outer.suffix (.var 3) (.var 0) (.num (tape z)))

private theorem findList :
    Proof [] (.all (.all (.imp (I.datum.finalAt r.plan.schedule.diagram)
      (.ex r.plan.schedule.values)))) :=
  Valuation.readList I.datum r.plan.schedule.item r.plan.test I.pieces

theorem recover (u : I.Lines.Reading) (z : B.ZAx)
    (list : Proof [] (.all (.all (.imp (I.datum.finalAt u.plan.schedule.diagram)
      (.ex u.plan.schedule.values))))) : Proof (ready u)
    (.imp (tailAt z) (.imp (.neg I.datum.hit) (finishes u z))) := by
  apply I.consequence
  intro N _ _ ρ ctx
  intro tail miss
  have final : sat ρ (I.datum.finalAt u.plan.schedule.diagram) :=
    (sat_and ..).mpr ⟨ctx _ (.tail _ (.head _)),(sat_and ..).mpr
      ⟨(sat_and ..).mpr ⟨ctx _ (.tail _ (.tail _ (.head _))),miss⟩,
        ctx _ (.tail _ (.tail _ (.tail _ (.head _))))⟩⟩
  have got : sat ρ (.ex u.plan.schedule.values) := by
    let σ := fun i : Fin 3 => ρ i.succ.succ
    have e : ρ = ext (ρ 0) (ext (ρ 1) σ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
    rw [e] at final ⊢
    exact sound list σ (ρ 1) (ρ 0) final
  obtain ⟨v,hv⟩ := (sat_ex ..).mp got
  unfold finishes
  refine (sat_ex ..).mpr ⟨v,(sat_and ..).mpr ⟨hv,?_⟩⟩
  change sat ρ (tailAt z) at tail
  rw [tailAt,sat_ex] at tail
  rw [oldest,sat_inst,I.Lines.suffix,sat_ex]
  obtain ⟨j,hj⟩ := tail
  exact ⟨j,(sat_suffix ..).mpr ((sat_suffix ..).mp hj)⟩

private theorem forceHit (u : I.Lines.Reading) (z : B.ZAx)
    (no : Proof u.plan.localCtx (.neg (oldest z)))
    (got : Proof (ready u) (.imp (tailAt z) (.imp (.neg I.datum.hit) (finishes u z)))) :
    Proof (ready u) (.imp (tailAt z) I.datum.hit) := by
  apply I.consequence
  intro N _ _ σ ctx
  rw [sat]
  intro last
  apply Classical.byContradiction
  intro miss
  have someList : sat σ (finishes u z) := soundCtx got σ ctx last miss
  unfold finishes at someList
  obtain ⟨v,hv⟩ := (sat_ex ..).mp someList
  obtain ⟨valList,tail⟩ := (sat_and ..).mp hv
  have final : sat σ (I.datum.finalAt u.plan.schedule.diagram) :=
    (sat_and ..).mpr ⟨ctx _ (.tail _ (.head _)),(sat_and ..).mpr
      ⟨(sat_and ..).mpr ⟨ctx _ (.tail _ (.tail _ (.head _))),miss⟩,
        ctx _ (.tail _ (.tail _ (.tail _ (.head _))))⟩⟩
  have acc : sat σ I.datum.accepted.lift.lift := ctx _ (.head _)
  have nil : SatCtx (ext v σ) [] := by simp [SatCtx]
  have localData : SatCtx (ext v σ) u.plan.localCtx :=
    ((nil.cons ((sat_lift ..).mpr acc)).cons ((sat_lift ..).mpr final)).cons valList
  have impossible := soundCtx no _ localData
  rw [sat] at impossible
  exact impossible tail

theorem bound (h : r.ZF) (z : B.ZAx) (bad : flag z.form = false) :
    Proof (ready r) (.imp (tailAt z) I.datum.hit) :=
  forceHit r z (excludes h z bad) (recover r z findList)

#print axioms recover
#print axioms bound
end LTF.LZ.Terminal
