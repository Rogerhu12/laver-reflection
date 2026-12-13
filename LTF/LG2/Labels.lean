import LTF.Endpoint.Fixed

/-! Raw labels for the fixed interpretation, in arbitrary PA models.
The member slot is used by the range restriction. It is absent from
the visit on the truth tag. The other reader checks the record itself. -/
namespace LTF.LG2
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint (q source)
open LTF.G.UnitPA (numeric numeric_spec positive positive_spec)
open LTF.G.UnitPA.Coded (visit reading truthTag number_below)
open LTF.D.Internal.Supply (hide)

set_option maxRecDepth 4096

variable {M : Type} [Ops M]

/-- The label β(0), as distinct from the cell code zero. -/
def rootLabel (M : Type) [Ops M] : M := pair (num 0) (num 0)

private theorem descriptor (ρ : Fin 8 → M) (z k x y t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) E.Coded.readAt) :
    sat (ext z ρ) q.record := by
  change sat _ E.Coded.record
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple,
    sat_sub, sat_sub, sat_sub]
  simp only [E.Coded.readAt, E.Coded.usingZ, E.Coded.lookup, E.Coded.rawRecord,
    E.Coded.Data.equations, hide, sat_ex, sat_and] at h ⊢
  obtain ⟨s,H,N,B,P,X,L,R,u,w,_⟩ := h
  exact ⟨s,H,N,B,P,X,L,R,u,w⟩

/-- Under a fresh variable, move just the second slot to that variable. -/
private def moveMember : Laver.Arith.Sub 13 14 :=
  Fin.cases (.var 1) (Fin.cases (.var 0) (fun i => .var i.succ.succ.succ))

set_option maxHeartbeats 2000000 in
private theorem unused : visit.sub moveMember = visit.lift := by rfl

private theorem moveVisit (σ : Fin 11 → M) (t y b : M)
    (h : sat (ext t (ext y σ)) visit) : sat (ext t (ext b σ)) visit := by
  have v := (sat_lift _ b visit).mpr h
  rw [← unused, sat_sub] at v
  have e : (fun i => val (ext b (ext t (ext y σ))) (moveMember i)) = ext t (ext b σ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [e] at v
  exact v

private theorem tagAt (σ : Fin 9 → M) (k x y t : M) :
    sat (ext t (ext y (ext x (ext k σ)))) truthTag.lift.lift.lift.lift ↔
      sat σ truthTag := by
  rw [sat_lift, sat_lift, sat_lift, sat_lift]

private theorem moveReading (ρ : Fin 8 → M) (z k x y t b : M)
    (off : ¬ sat (ext z ρ) q.record)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) source.visit) :
    sat (ext t (ext b (ext x (ext k (ext z ρ))))) source.visit := by
  change sat _ (reading E.Coded.readAt) at h
  change sat _ (reading E.Coded.readAt)
  rw [reading, sat_and] at h ⊢
  have tag : sat (ext z ρ) truthTag := by
    apply Classical.byContradiction
    intro no
    exact off (descriptor ρ z k x y t (h.2 (fun u => no ((tagAt ..).mp u))))
  exact ⟨fun _ => moveVisit _ t y b (h.1 ((tagAt ..).mpr tag)),
    fun no => (no ((tagAt ..).mpr tag)).elim⟩

/-- A successful off-record read keeps the marker, time and first
input. The new label has cell code zero and is in range at any marker. -/
theorem moveRead (ρ : Fin 8 → M) (z k x y : M)
    (off : ¬ sat (ext z ρ) q.record)
    (h : sat (ext y (ext x (ext k (ext z ρ)))) source.query.read) :
    sat (ext (rootLabel M) (ext x (ext k (ext z ρ)))) source.query.read := by
  rw [I.Query.read, sat_inst] at h ⊢
  let σ := ext x (ext k (ext z ρ))
  have read := (sat_and (ext (val (ext y σ) source.query.answer) (ext y σ))
    source.query.inRange.lift source.visit).mp h
  have input := (sat_lift ..).mp read.1
  change sat (ext y (ext x (ext k (ext z ρ))))
    (.and (.eq (.var 1) G.UnitPA.Data.zero.lift.lift.lift.lift)
    (F.Internal.skip (F.Internal.skip source.range))) at input
  rw [sat_and, sat, val_lift, val_lift, val_lift, val_lift,
    I.sat_skip, I.sat_skip] at input
  obtain ⟨p,hp,_⟩ := (source.range_spec ρ y z).mp input.2
  have range : sat (ext (rootLabel M) (ext z ρ)) source.range :=
    (source.range_spec ..).mpr ⟨p,hp,number_below (ext (rootLabel M) (ext p ρ))
      (.var 0) (.var 1) (num 0) rfl⟩
  have inp : sat (ext (rootLabel M) σ) source.query.inRange := by
    change sat (ext (rootLabel M) (ext x (ext k (ext z ρ))))
      (.and (.eq (.var 1) G.UnitPA.Data.zero.lift.lift.lift.lift)
      (F.Internal.skip (F.Internal.skip source.range)))
    rw [sat_and, sat, val_lift, val_lift, val_lift, val_lift, I.sat_skip, I.sat_skip]
    exact ⟨input.1,range⟩
  exact (sat_and _ source.query.inRange.lift source.visit).mpr
    ⟨(sat_lift ..).mpr inp,moveReading ρ z k x y
      (val (ext y σ) source.query.answer) (rootLabel M) off read.2⟩

variable [IsPA M]

theorem notRecord (ρ : Fin 8 → M) : ¬ sat (ext (rootLabel M) ρ) q.record := by
  intro h
  change sat _ E.Coded.record at h
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple,
    sat_sub, sat_sub, sat_sub] at h
  simp only [E.Coded.rawRecord, E.Coded.Data.equations, hide, sat_ex, sat_and] at h
  obtain ⟨s,H,N,B,P,X,L,R,_,w⟩ := h
  let u : Fin 9 → M := ext N (ext B (ext X (ext (num 3) (ext (num 4)
    (ext P (ext L (ext (num 1) (ext (num 2) Fin.elim0))))))))
  have eq : pair (num 0) (num 0) = pair s (pair H (A.Model.pack u)) := w
  have pos := pair_pos H (A.Model.pack u)
  rw [← (pair_inj eq).2] at pos
  exact lt_irrefl _ pos

theorem notPositive (ρ : Fin 8 → M) (p : M) :
    ¬ sat (ext p (ext (rootLabel M) ρ)) positive := by
  intro h
  obtain ⟨u,v,e⟩ := (positive_spec ..).mp h
  have eq : pair (num 0) (num 0) = pair (pair p u) v := e
  have pos := pair_pos p u
  rw [← (pair_inj eq).1] at pos
  exact lt_irrefl _ pos

theorem notNumeric (ρ : Fin 8 → M) (y : M) :
    ¬ sat (ext y (ext (rootLabel M) ρ)) numeric := by
  intro h
  obtain ⟨u,v,_,e,ltuv⟩ := (numeric_spec ..).mp h
  have eq : pair (num 0) (num 0) = pair (num 0) v := e
  rw [← (pair_inj eq).2] at ltuv
  exact not_lt_zero _ ltuv

end LTF.LG2
