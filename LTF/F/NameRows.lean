import LTF.F.FixedVisits

/-! Test the rows used by H5.extra at the actual value of the
numeric label beta(0). The proof uses the non-record branch as well
as the restriction branch of the fixed raw membership formula. -/
namespace LTF.F.Live.Names
open Laver.Arith LTF.A.Model
open LTF.F.Joint.Decode (hidden)
open LTF.Endpoint (q source outside found cut edge route)
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (sat_read cellBelow number_below visit truthTag reading)
open LTF.E.Coded (record readAt usingZ lookup fields onTriple rawRecord)

variable {M : Type} [Ops M] [IsPA M]

def nilName : M := pair (num 0) (num 0)

def Record (r Z : M) : Prop :=
  ∃ a b c d p x l h : M,
    r = pair a (pair b (pair c (pair d (pair p (pair x (pair l (pair h (num 0)))))))) ∧
    Z = pair a (pair b (pair c (pair d (pair x (pair (num 3) (pair (num 4)
      (pair p (pair l (pair (num 1) (pair (num 2) (num 0)))))))))))

theorem recordAt (ρ : Fin 8 → M) (Z : M) :
    sat (ext Z ρ) q.record ↔ Record (ρ 3) Z := by
  change sat (ext Z ρ) record ↔ _
  simp only [record,onTriple,rawRecord,sat_sub,D.Internal.Supply.hide,sat_ex,
    E.Coded.Data.equations,sat_and,Record]
  <;> rfl

theorem readRecord (ρ : Fin 8 → M) (Z k x y t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext Z ρ))))) readAt) :
    sat (ext Z ρ) q.record := by
  simp only [readAt,usingZ,lookup,D.Internal.Supply.hide,sat_ex,sat_and] at h
  obtain ⟨a,b,c,d,p,v,l,w,hr,hz,_⟩ := h
  exact (recordAt ρ Z).mpr ⟨a,b,c,d,p,v,l,w,hr,hz⟩

theorem nilNotRecord (ρ : Fin 8 → M) : ¬ sat (ext nilName ρ) q.record := by
  intro h
  obtain ⟨a,b,c,d,p,x,l,w,_,eq⟩ := (recordAt ρ _).mp h
  have e := (pair_inj eq).2
  exact not_lt_zero _ (lt_of_lt_of_le (pair_pos _ _) (show le _ (num 0) from .inr e.symm))

/-- The constant-test visit has no occurrence of the second input. -/
theorem visitInput (ρ : Fin 9 → M) (k x y t y' : M)
    (h : sat (ext t (ext y (ext x (ext k ρ)))) visit) :
    sat (ext t (ext y' (ext x (ext k ρ)))) visit := by
  rw [visit,hidden] at h ⊢
  obtain ⟨η,hη⟩ := h
  exact ⟨η,hη⟩

theorem changeRead (ρ : Fin 8 → M) (Z k x y t : M)
    (no : ¬ sat (ext Z ρ) q.record)
    (h : sat (ext t (ext y (ext x (ext k (ext Z ρ))))) (reading readAt)) :
    sat (ext t (ext nilName (ext x (ext k (ext Z ρ))))) (reading readAt) := by
  simp only [reading,sat_and,sat,sat_lift] at h ⊢
  refine ⟨fun tag => visitInput _ k x y t _ (h.1 tag),?_⟩
  exact fun hn => (no (readRecord ρ Z k x y t (h.2 hn))).elim

theorem shiftRead (ρ : Fin 8 → M) (Z k x y : M)
    (no : ¬ sat (ext Z ρ) q.record)
    (h : sat (ext y (ext x (ext k (ext Z ρ)))) source.query.read) :
    sat (ext nilName (ext x (ext k (ext Z ρ)))) source.query.read := by
  rw [I.Query.read,sat_inst] at h ⊢
  let time := val (ext y (ext x (ext k (ext Z ρ)))) source.query.answer
  change sat (ext time (ext y (ext x (ext k (ext Z ρ)))))
    (.and source.query.inRange.lift (reading readAt)) at h
  change sat (ext time (ext nilName (ext x (ext k (ext Z ρ)))))
    (.and source.query.inRange.lift (reading readAt))
  rw [sat_and,sat_lift] at h ⊢
  refine ⟨?_,changeRead ρ Z k x y time no h.2⟩
  have ok := h.1
  change sat _ (.and (.eq (.var 1) G.UnitPA.Data.zero.lift.lift.lift.lift)
    (Internal.skip (Internal.skip source.range))) at ok ⊢
  rw [sat_and,sat,val_lift,val_lift,val_lift,val_lift,I.sat_skip,I.sat_skip,
    source.range_spec] at ok ⊢
  obtain ⟨hx,p,hp,_⟩ := ok
  exact ⟨hx,p,hp,number_below (ext nilName (ext p ρ)) (.var 0) (.var 1) (num 0) rfl⟩

theorem outsideMove (ρ : Fin 8 → M) (y z : M)
    (no : ¬ sat (ext z ρ) q.record) (h : sat (ext y (ext z ρ)) outside) :
    sat (ext nilName (ext z ρ)) outside := by
  rw [outside,G.UnitPA.Data.edge,sat,sat,source.apply_args] at h ⊢
  intro hn
  apply shiftRead ρ z _ _ y no
  apply h
  intro a
  obtain ⟨u,v,_,hz,ltv⟩ := (numeric_spec ρ y z).mp a
  exact hn ((numeric_spec ρ nilName z).mpr
    ⟨num 0,v,rfl,hz,lt_of_le_of_lt (zero_le u) ltv⟩)

theorem outsideEmpty (ρ : Fin 8 → M) (y : M) :
    ¬ sat (ext y (ext nilName ρ)) outside := by
  rw [outside,G.UnitPA.Data.edge,sat,sat,source.apply_args]
  intro h
  have hn : ¬ sat (ext y (ext nilName ρ)) numeric := by
    intro e
    obtain ⟨u,v,_,eq,hu⟩ := (numeric_spec ρ y nilName).mp e
    rw [← (pair_inj eq).2] at hu
    exact not_lt_zero u hu
  have a := source.answer_domain ρ _ _ y nilName (h hn)
  obtain ⟨p,hp,_⟩ := (source.range_spec ρ y nilName).mp a
  obtain ⟨c,w,e⟩ := (positive_spec ..).mp hp
  have b := (pair_inj e).1
  exact not_lt_zero _ (lt_of_lt_of_le (pair_pos _ _) (show le _ (num 0) from .inr b.symm))

theorem cutMove (ρ : Fin 8 → M) (y z : M) (h : sat (ext y (ext z ρ)) cut) :
    sat (ext nilName (ext z ρ)) cut := by
  rw [cut,sat_ex] at h ⊢
  obtain ⟨p,hp⟩ := h
  rw [sat_and,I.sat_skip] at hp
  refine ⟨p,?_⟩
  rw [sat_and,I.sat_skip]
  refine ⟨hp.1,?_⟩
  rw [sat_sub,sat_sub]
  exact number_below _ _ _ (num 0) rfl

theorem edgeMove (ρ : Fin 8 → M) (y z : M) (h : sat (ext y (ext z ρ)) edge) :
    sat (ext nilName (ext z ρ)) edge := by
  simp only [edge,sat_and,sat,sat_lift] at h ⊢
  exact ⟨fun hr => ⟨cutMove ρ y z (h.1 hr).1,(h.1 hr).2⟩,
    fun no => outsideMove ρ y z no (h.2 no)⟩

theorem edgeEmpty (ρ : Fin 8 → M) (y : M) :
    ¬ sat (ext y (ext nilName ρ)) edge := by
  simp only [edge,sat_and,sat,sat_lift]
  exact fun h => outsideEmpty ρ y (h.2 (nilNotRecord ρ))

#print axioms edgeEmpty
#print axioms edgeMove
end LTF.F.Live.Names
