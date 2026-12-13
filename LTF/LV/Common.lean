import LTF.LV.Visit

/-! A property of the fixed H5 reader. Every inhabited row contains the
bottom numeral, whose own row is empty. No qualification, time budget or
claim about the existence of a trial is used. -/
namespace LTF.LV
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.G.UnitPA (numeric numeric_spec positive_spec Data)
open LTF.G.UnitPA.Coded (number_below reading)
open LTF.F.Internal (skip)
open LTF.D.Internal.Supply (hide)

set_option maxRecDepth 4096
variable {M : Type} [Ops M]

def bot : M := pair (num 0) (num 0)

/-- The alternative reader authenticates Z against the ambient trial. -/
private theorem recordOfUse (ρ : Fin 8 → M) (z k x y t : M) (p : Form 21)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) (E.Coded.usingZ p)) :
    sat (ext z ρ) q.record := by
  change sat _ E.Coded.record
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple,
    sat_sub, sat_sub, sat_sub]
  simp only [E.Coded.usingZ, E.Coded.lookup, E.Coded.rawRecord, hide,
    E.Coded.Data.equations, sat_ex, sat_and] at h ⊢
  obtain ⟨s,H,n,B,P,X,L,R,trial,recEq,_⟩ := h
  exact ⟨s,H,n,B,P,X,L,R,trial,recEq⟩

private theorem changeReader (ρ : Fin 8 → M) (z k x y t : M)
    (nr : ¬ sat (ext z ρ) q.record)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) (reading E.Coded.readAt)) :
    sat (ext t (ext bot (ext x (ext k (ext z ρ))))) (reading E.Coded.readAt) := by
  simp only [reading, sat_and, sat, sat_lift] at h ⊢
  constructor
  · exact fun tag => (visit_change _ t y bot).mp (h.1 tag)
  · intro nt
    have used := h.2 nt
    unfold E.Coded.readAt at used
    exact (nr (recordOfUse ρ z k x y t _ used)).elim

/-- In the outside branch the answer index depends on k and the fixed
depth. It is unchanged when replacing the member y. -/
private theorem readAt (ρ : Fin 8 → M) (y z : M) :
    let τ := ext (val ρ Data.zero) (ext (val ρ source.start) (ext z ρ))
    let t := val (ext (num 0) τ) source.query.answer
    sat (ext y τ) source.query.read ↔ sat (ext y (ext z ρ)) source.range ∧
      sat (ext t (ext y τ)) (reading E.Coded.readAt) := by
  intro τ t
  rw [I.Query.read, sat_inst]
  change sat (ext t (ext y τ)) (.and source.query.inRange.lift
    (reading E.Coded.readAt)) ↔ _
  rw [sat_and, sat_lift]
  refine and_congr ?_ Iff.rfl
  change sat (ext y τ) (.and (.eq (.var 1) Data.zero.lift.lift.lift.lift)
    (skip (skip source.range))) ↔ _
  unfold τ
  rw [sat_and, sat, val_lift, val_lift, val_lift, val_lift, I.sat_skip, I.sat_skip]
  exact ⟨And.right, fun h => ⟨rfl,h⟩⟩

variable [IsPA M]

private theorem notRecord (ρ : Fin 8 → M) : ¬ sat (ext bot ρ) q.record := by
  intro h
  change sat _ E.Coded.record at h
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub] at h
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and] at h
  obtain ⟨s,H,n,d,p,x,l,v,_,eq⟩ := h
  let rest : Fin 9 → M := ext n (ext d (ext x (ext (num 3) (ext (num 4)
    (ext p (ext l (ext (num 1) (ext (num 2) Fin.elim0))))))))
  have e : pair (num 0) (num 0) = pair s (pair H (A.Model.pack rest)) := eq
  have pos := pair_pos H (A.Model.pack rest)
  rw [← (pair_inj e).2] at pos
  exact lt_irrefl _ pos

theorem emptyBot (ρ : Fin 8 → M) (y : M) : ¬ sat (ext y (ext bot ρ)) edge := by
  intro h
  have neg := fun e => notRecord ρ ((sat_lift (ext bot ρ) y q.record).mp e)
  have out : sat (ext y (ext bot ρ)) source.edge := ((sat_and ..).mp h).2 neg
  have non : ¬ sat (ext y (ext bot ρ)) numeric := by
    intro hn
    obtain ⟨u,v,_,e,k⟩ := (numeric_spec ..).mp hn
    have ev : num 0 = v := (pair_inj e).2
    rw [← ev] at k
    exact not_lt_of_le (zero_le u) k
  rw [Data.edge, sat, sat, source.apply_args] at out
  have ran := source.answer_domain ρ _ _ _ _ (out non)
  obtain ⟨p,hp,_⟩ := (source.range_spec ..).mp ran
  obtain ⟨a,b,e⟩ := (positive_spec ..).mp hp
  have ep : num 0 = pair p a := (pair_inj e).1
  have pos := pair_pos p a
  rw [← ep] at pos
  exact lt_irrefl _ pos

private theorem changeCut (ρ : Fin 8 → M) (y z : M)
    (h : sat (ext y (ext z ρ)) cut) : sat (ext bot (ext z ρ)) cut := by
  rw [cut, sat_ex] at h ⊢
  obtain ⟨b,e⟩ := h
  refine ⟨b,?_⟩
  rw [sat_and, I.sat_skip] at e ⊢
  refine ⟨e.1,?_⟩
  rw [sat_sub, sat_sub]
  exact number_below _ _ _ (num 0) rfl

private theorem changeOutside (ρ : Fin 8 → M) (y z : M)
    (nr : ¬ sat (ext z ρ) q.record)
    (h : sat (ext y (ext z ρ)) source.edge) :
    sat (ext bot (ext z ρ)) source.edge := by
  rw [Data.edge, sat, sat, source.apply_args] at h ⊢
  intro non
  by_cases hn : sat (ext y (ext z ρ)) numeric
  · obtain ⟨u,v,_,e,k⟩ := (numeric_spec ..).mp hn
    exact (non ((numeric_spec ..).mpr
      ⟨num 0,v,rfl,e,lt_of_le_of_lt (zero_le u) k⟩)).elim
  obtain ⟨ran,read⟩ := (readAt ρ y z).mp (h hn)
  obtain ⟨p,hp,_⟩ := (source.range_spec ..).mp ran
  refine (readAt ρ bot z).mpr ⟨(source.range_spec ..).mpr ⟨p,hp,?_⟩,
    changeReader ρ z _ _ y _ nr read⟩
  exact number_below (ext bot (ext p ρ)) (.var 0) (.var 1) (num 0) rfl

theorem commonBot (ρ : Fin 8 → M) {y z : M} (h : sat (ext y (ext z ρ)) edge) :
    sat (ext bot (ext z ρ)) edge := by
  simp only [edge, sat_and, sat, sat_lift] at h ⊢
  exact ⟨fun hz => ⟨changeCut ρ y z (h.1 hz).1,(h.1 hz).2⟩,
    fun nr => changeOutside ρ y z nr (h.2 nr)⟩

end LTF.LV
