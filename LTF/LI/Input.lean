import LTF.LI.Inclusion

namespace LTF.LI
open Laver.Arith LTF.A.Model
open LTF.Endpoint (q source)
open LTF.G.UnitPA.Coded (truthTag visit reading)
open LTF.D.Internal.Supply (hide)

set_option maxRecDepth 4096
variable {M : Type} [Ops M]

private theorem readRecord (ρ : Fin 8 → M) (z k x y t : M)
    (h : sat (ext t (ext y (ext x (ext k (ext z ρ))))) E.Coded.readAt) :
    sat (ext z ρ) q.record := by
  change sat _ E.Coded.record
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub]
  simp only [E.Coded.readAt, E.Coded.usingZ, E.Coded.lookup,
    E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and] at h ⊢
  obtain ⟨s,H,N,B,P,X,L,R,trial,desc,_⟩ := h
  exact ⟨s,H,N,B,P,X,L,R,trial,desc⟩

def input (ρ : Fin 8 → M) (z y : M) :=
  ext y (ext (val ρ G.UnitPA.Data.zero) (ext (val ρ source.start) (ext z ρ)))

def activeAt (ρ : Fin 8 → M) (z : M) :=
  let σ := input ρ z (num 0)
  sat (ext (val σ source.query.answer) σ) source.visit

theorem atInput (ρ : Fin 8 → M) (z y : M) (no : ¬ sat (ext z ρ) q.record) :
    sat (ext (val (input ρ z y) source.query.answer) (input ρ z y)) source.visit ↔
      (sat (ext z ρ) truthTag ∧
        sat (ext (val (input ρ z (num 0)) source.query.answer) (input ρ z (num 0))) visit) := by
  let k := val ρ source.start
  let x := val ρ G.UnitPA.Data.zero
  let t := val (input ρ z (num 0)) source.query.answer
  change sat (ext t (ext y (ext x (ext k (ext z ρ))))) (reading E.Coded.readAt) ↔ _
  simp only [reading,sat_and,sat,sat_lift]
  have same := LT3.visitChange (ext x (ext k (ext z ρ))) t y (num 0)
  constructor
  · intro h
    have tag : sat (ext z ρ) truthTag := Classical.byContradiction fun neg =>
      no (readRecord ρ z k x y t (h.2 neg))
    exact ⟨tag,same.mp (h.1 tag)⟩
  · exact fun h => ⟨fun _ => same.mpr h.2,fun neg => (neg h.1).elim⟩

end LTF.LI
