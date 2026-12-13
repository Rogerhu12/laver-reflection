import LTF.Endpoint.Fixed

namespace LTF.LA5
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.D.Internal.Supply (hide)
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (number_below truthTag reading visit cellBelow orbit sat_read)
open LaverReflection (slot someF both)

set_option maxRecDepth 8192
set_option maxHeartbeats 220000

variable {M : Type} [Ops M]

def rootName : M := pair (num 0) (num 0)

theorem isRecord (ρ : Fin 8 → M) (z k a x t : M)
    (h : sat (ext t (ext x (ext a (ext k (ext z ρ))))) E.Coded.readAt) :
    sat (ext z ρ) q.record := by
  simp only [E.Coded.readAt, E.Coded.usingZ, E.Coded.lookup, hide, sat_ex, sat_and] at h
  obtain ⟨s,b,n,d,p,w,l,v,trial,recEq,_⟩ := h
  change sat _ E.Coded.record
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub]
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and]
  exact ⟨s,b,n,d,p,w,l,v,trial,recEq⟩

variable [IsPA M]

theorem noRecord (ρ : Fin 8 → M) : ¬sat (ext rootName ρ) q.record := by
  intro h
  change sat _ E.Coded.record at h
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub] at h
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and] at h
  obtain ⟨s,b,n,d,p,w,l,v,_,e⟩ := h
  let rest : Fin 9 → M := ext n (ext d (ext w (ext (num 3) (ext (num 4)
    (ext p (ext l (ext (num 1) (ext (num 2) Fin.elim0))))))))
  have eq : pair (num 0) (num 0) = pair s (pair b (A.Model.pack rest)) := e
  have pos := pair_pos b (A.Model.pack rest)
  rw [← (pair_inj eq).2] at pos
  exact lt_irrefl _ pos

end LTF.LA5
