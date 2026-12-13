import LTF.LA34.Coordinates
import LTF.Endpoint.Fixed
import LTF.B.HeadModel

/-! Distinguish the empty numeric row from records and positive rows. -/
namespace LTF.LA34
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (cellBelow number_below truthTag reading visit tests parameters sat_read)
open LTF.D.Internal.Supply (hide)
open LTF.F.Internal (skip)
open Coordinates (digitAt visitTestAt orbitAt)

set_option maxRecDepth 4096
set_option maxHeartbeats 460000
variable {M : Type} [Ops M]

def bot (M : Type) [Ops M] : M := pair (num 0) (num 0)

theorem readRecord (ρ : Fin 8 → M) (z k x y t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) E.Coded.readAt) :
    sat (ext z ρ) q.record := by
  simp only [E.Coded.readAt, E.Coded.usingZ, E.Coded.lookup, hide, sat_ex, sat_and] at h
  obtain ⟨s,H,N,B,P,X,L,R,trial,recEq,_⟩ := h
  change sat _ E.Coded.record
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub, sat_sub, sat_sub]
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and]
  exact ⟨s,H,N,B,P,X,L,R,trial,recEq⟩

variable [IsPA M]

theorem botNotRecord (ρ : Fin 8 → M) : ¬ sat (ext (bot M) ρ) q.record := by
  intro h
  change sat _ E.Coded.record at h
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub, sat_sub, sat_sub] at h
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and] at h
  obtain ⟨s,H,N,B,P,X,L,R,_,recEq⟩ := h
  let f : Fin 9 → M := ext N (ext B (ext X (ext (num 3) (ext (num 4)
    (ext P (ext L (ext (num 1) (ext (num 2) Fin.elim0))))))))
  have e : pair (num 0) (num 0) = pair s (pair H (A.Model.pack f)) := recEq
  exact _root_.LTF.B.HeadCheck.nonzero _ _ (pair_inj e).2.symm

theorem botEmpty (ρ : Fin 8 → M) (y : M) : ¬ sat (ext y (ext (bot M) ρ)) edge := by
  intro h
  rw [edge, sat_and] at h
  have out := h.2 (fun g => botNotRecord ρ ((sat_lift ..).mp g))
  have n : ¬ sat (ext y (ext (bot M) ρ)) numeric := by
    intro hn
    obtain ⟨u,v,_,e,ltuv⟩ := (numeric_spec ..).mp hn
    have eq : num 0 = v := (pair_inj (show pair (num 0) (num 0) = pair (num 0) v from e)).2
    rw [← eq] at ltuv
    exact not_lt_zero _ ltuv
  change ¬ sat (ext y (ext (bot M) ρ)) numeric → sat (ext y (ext (bot M) ρ)) (source.query.read.sub source.args) at out
  have rr := source.answer_domain ρ _ _ y (bot M) ((source.apply_args ..).mp (out n))
  obtain ⟨p,hp,_⟩ := (source.range_spec ..).mp rr
  obtain ⟨t,b,e⟩ := (positive_spec ..).mp hp
  exact _root_.LTF.B.HeadCheck.nonzero p t
    (pair_inj (show pair (num 0) (num 0) = pair (pair p t) b from e)).1.symm

theorem cutBot (ρ : Fin 8 → M) (y z : M) (h : sat (ext y (ext z ρ)) cut) :
    sat (ext (bot M) (ext z ρ)) cut := by
  rw [cut, sat_ex] at h ⊢
  obtain ⟨p,hp⟩ := h
  refine ⟨p,?_⟩
  rw [sat_and,I.sat_skip,sat_sub,sat_sub]
  rw [sat_and,I.sat_skip] at hp
  exact ⟨hp.1, number_below _ _ _ (num 0) rfl⟩

end LTF.LA34
