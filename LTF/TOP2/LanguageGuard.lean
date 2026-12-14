import LTF.G.CodedUnit

/-!
# Check the complete original history on the truth branch

A raw truth visit can inspect its cut without reading the seventh cell
field. Require the query's original record test at that label. The
answer time, copy graph and all eight trial parameters stay fixed.
The comparison at the selected record is unchanged. Other rows retain
the numeric rule and the original alternative reader.
-/
namespace LTF.TOP2.Guard
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA (Data numeric positive not_numeric)
open LTF.G.UnitPA.Coded (data q truthTag reading history linked)
open LTF.I.Lines (Reading)

variable (f : Form 10) (o : Form 13)
variable {M : Type} [Ops M]

def guarded : Data :=
  { data f o with visit :=
      .and (reading o)
        (.imp truthTag.lift.lift.lift.lift (q f o).record.lift.lift.lift.lift) }

def levels (lower upper : Form 9) (sim : Form 10) : I.Levels :=
  (guarded f o).levels lower upper sim

theorem copy (lower upper : Form 9) (sim : Form 10) :
    (levels f o lower upper sim).copy =
      (G.UnitPA.Coded.levels f o lower upper sim).copy := rfl

theorem read (ρ : Fin 8 → M) (z k x y : M) :
    let σ := ext y (ext x (ext k (ext z ρ)))
    sat σ (guarded f o).query.read ↔ sat σ (q f o).read ∧
      (sat (ext z ρ) truthTag → sat (ext z ρ) (q f o).record) := by
  intro σ
  let τ := ext (val σ (q f o).answer) σ
  have tag : sat τ truthTag.lift.lift.lift.lift ↔ sat (ext z ρ) truthTag := by
    unfold τ σ
    rw [sat_lift,sat_lift,sat_lift,sat_lift]
  have valid : sat τ (q f o).record.lift.lift.lift.lift ↔
      sat (ext z ρ) (q f o).record := by
    unfold τ σ
    rw [sat_lift,sat_lift,sat_lift,sat_lift]
  rw [I.Query.read,sat_inst,I.Query.read,sat_inst]
  change sat τ (.and (q f o).inRange.lift
      (.and (reading o) (.imp truthTag.lift.lift.lift.lift
        (q f o).record.lift.lift.lift.lift))) ↔
    sat τ (.and (q f o).inRange.lift (reading o)) ∧ _
  have check := imp_congr tag valid
  constructor
  · intro h
    obtain ⟨d,r⟩ := (sat_and ..).mp h
    obtain ⟨a,b⟩ := (sat_and ..).mp r
    exact ⟨(sat_and ..).mpr ⟨d,a⟩,check.mp b⟩
  · rintro ⟨h,b⟩
    obtain ⟨d,a⟩ := (sat_and ..).mp h
    exact (sat_and ..).mpr ⟨d,(sat_and ..).mpr ⟨a,check.mpr b⟩⟩

/-- The same label and every query time, with no standardness
condition on the trial length or either input. -/
theorem replies (ρ : Fin 8 → M) (z : M) (hz : sat (ext z ρ) (q f o).record) :
    sat (ext z ρ) (guarded f o).replies ↔ sat (ext z ρ) (data f o).replies := by
  have eq (k x y : M) := (read f o ρ z k x y).trans (and_iff_left (fun _ => hz))
  constructor
  · intro h k x y scope
    exact (sat_iff ..).mpr ((eq k x y).symm.trans ((sat_iff ..).mp (h k x y scope)))
  · intro h k x y scope
    exact (sat_iff ..).mpr ((eq k x y).trans ((sat_iff ..).mp (h k x y scope)))

theorem lawAt (ρ : Fin 8 → M) :
    sat ρ (guarded f o).query.law ↔ sat ρ (q f o).law := by
  rw [I.Query.law,sat_ex,I.Query.law,sat_ex]
  apply exists_congr
  intro z
  constructor
  · intro h
    obtain ⟨hz,a⟩ := (sat_and ..).mp h
    exact (sat_and ..).mpr ⟨hz,(replies f o ρ z hz).mp a⟩
  · intro h
    obtain ⟨hz,a⟩ := (sat_and ..).mp h
    exact (sat_and ..).mpr ⟨hz,(replies f o ρ z hz).mpr a⟩

theorem law (Γ : Context 8) :
    Proof Γ (.iff (guarded f o).query.law (q f o).law) := by
  apply I.consequence
  intro N _ _ ρ _
  exact (sat_iff ..).mpr (lawAt f o ρ)

private theorem raw (d : Data) (ρ : Fin 8 → M) (y z : M) :
    sat (ext y (ext z ρ)) d.edge ↔
      (¬ sat (ext y (ext z ρ)) numeric →
        sat (ext y (ext (val ρ Data.zero) (ext (val ρ d.start) (ext z ρ)))) d.query.read) := by
  rw [Data.edge,sat,sat,d.apply_args]

theorem edgeAt (ρ : Fin 8 → M) (y z : M) :
    sat (ext y (ext z ρ)) (guarded f o).edge ↔
      sat (ext y (ext z ρ)) (data f o).edge ∧
      (¬ sat (ext y (ext z ρ)) numeric →
        sat (ext z ρ) truthTag → sat (ext z ρ) (q f o).record) := by
  rw [raw,raw]
  have eq := read f o ρ z (val ρ (data f o).start) (val ρ Data.zero) y
  exact ⟨fun h => ⟨fun n => (eq.mp (h n)).1,fun n => (eq.mp (h n)).2⟩,
    fun h n => eq.mpr ⟨h.1 n,h.2 n⟩⟩

theorem alternative (ρ : Fin 8 → M) (y z : M) (off : ¬ sat (ext z ρ) truthTag) :
    sat (ext y (ext z ρ)) (guarded f o).edge ↔ sat (ext y (ext z ρ)) (data f o).edge :=
  (edgeAt f o ρ y z).trans (and_iff_left (fun _ h => (off h).elim))

theorem selected (ρ : Fin 8 → M) (y z : M) (hz : sat (ext z ρ) (q f o).record) :
    sat (ext y (ext z ρ)) (guarded f o).edge ↔ sat (ext y (ext z ρ)) (data f o).edge :=
  (edgeAt f o ρ y z).trans (and_iff_left (fun _ _ => hz))

theorem truth [IsPA M] (ρ : Fin 8 → M) (p y z : M)
    (pos : sat (ext p (ext z ρ)) positive) (tag : sat (ext z ρ) truthTag) :
    sat (ext y (ext z ρ)) (guarded f o).edge ↔
      sat (ext y (ext z ρ)) (data f o).edge ∧ sat (ext z ρ) (q f o).record :=
  (edgeAt f o ρ y z).trans (and_congr Iff.rfl
    ⟨fun h => h (not_numeric ρ p y z pos) tag,fun h _ _ => h⟩)

theorem checked [IsPA M] (ρ : Fin 8 → M) (p y z : M)
    (pos : sat (ext p (ext z ρ)) positive) (tag : sat (ext z ρ) truthTag)
    (edge : sat (ext y (ext z ρ)) (guarded f o).edge) :
    sat (ext z ρ) history ∧ sat (ext z ρ) linked := by
  have recd := ((truth f o ρ p y z pos tag).mp edge).2
  have h := ((data f o).record_spec ρ z).mp recd
  have a := ((sat_and _ truthTag history).mp h.1).2
  exact ⟨a,G.UnitPA.Coded.source ρ z a⟩

/-- Transport the query law alone. The witness still contains the
record, all its replies and the raw row equality on this new edge. -/
theorem witness (Γ : Context 8) :
    Proof ((q f o).law :: Γ) (guarded f o).witnessed := by
  apply I.consequence
  intro N _ _ ρ ctx
  have tail : SatCtx ρ Γ := fun _ h => ctx _ (.tail _ h)
  have h := (lawAt f o ρ).mpr (ctx _ (.head _))
  exact soundCtx ((guarded f o).witness Γ) ρ (tail.cons h)

theorem active (r : Reading) : Proof (r.qualified (q f o))
    (.and I.Trial.atTriple.lift.lift.lift
      (.and (guarded f o).witnessed (.all (.imp (q f o).record linked)))) :=
  .pair ((G.UnitPA.Coded.selected_trial r).more _)
    (.pair (witness f o r.selected) (G.UnitPA.Coded.source_in_PA f o _))

variable (lower upper : Form 9) (sim : Form 10)

theorem unit (Γ : Context 8) :
    (levels f o lower upper sim).Unit ((q f o).law :: Γ) := by
  apply I.consequence
  intro N _ _ ρ ctx
  have h := (lawAt f o ρ).mpr (ctx _ (.head _))
  obtain ⟨z,_,_,row⟩ := (guarded f o).same_record ρ h
  exact ((guarded f o).row_spec lower upper sim ρ).mpr ⟨z,row⟩

/-- Use the original checked query and qualification context. All
remaining representation and top obligations refer to the new edge. -/
theorem top (r : Reading)
    (make : (q f o).Make r.selected) (time : (q f o).Time r.selected)
    (forward : (q f o).Forward r.selected)
    (trim : (levels f o lower upper sim).Trim (r.qualified (q f o)))
    (wf : (levels f o lower upper sim).WellFounded (r.qualified (q f o)))
    (inc : (levels f o lower upper sim).Inclusion (r.qualified (q f o)))
    (inv : (levels f o lower upper sim).Invariant (r.qualified (q f o)))
    (finish : r.Top (q f o) (levels f o lower upper sim)) :
    Proof r.selected (r.level.inst Reading.height) :=
  r.topOfRecord (q f o) (levels f o lower upper sim) make time
    ((data f o).domain _) ((data f o).decision _) forward ((data f o).reverse _)
    (unit f o lower upper sim r.selected) trim wf inc inv finish

#print axioms copy
#print axioms read
#print axioms replies
#print axioms law
#print axioms edgeAt
#print axioms alternative
#print axioms selected
#print axioms truth
#print axioms checked
#print axioms witness
#print axioms active
#print axioms unit
#print axioms top
end LTF.TOP2.Guard
