import LTF.LA34.Test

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

variable [IsPA M]

private theorem readBot (ρ : Fin 8 → M) (z k x y : M)
    (nr : ¬ sat (ext z ρ) q.record)
    (h : sat (ext y (ext x (ext k (ext z ρ)))) source.query.read) :
    sat (ext (bot M) (ext x (ext k (ext z ρ)))) source.query.read := by
  rw [I.Query.read, sat_inst] at h ⊢
  let t := val (ext y (ext x (ext k (ext z ρ)))) source.query.answer
  have unpack (v : M) :
      sat (ext t (ext v (ext x (ext k (ext z ρ))))) source.query.readAt ↔
      (x = val ρ G.UnitPA.Data.zero ∧ sat (ext v (ext z ρ)) source.range) ∧
        ((sat (ext z ρ) truthTag → sat (ext t (ext v (ext x (ext k (ext z ρ))))) visit) ∧
         (¬ sat (ext z ρ) truthTag → sat (ext t (ext v (ext x (ext k (ext z ρ))))) E.Coded.readAt)) := by
    change sat _ (Form.and (Form.and (.eq (.var 1) G.UnitPA.Data.zero.lift.lift.lift.lift)
      (skip (skip source.range))).lift (reading E.Coded.readAt)) ↔ _
    rw [sat_and,sat_lift,sat_and,I.sat_skip,I.sat_skip,reading,sat_and]
    have tag : sat (ext t (ext v (ext x (ext k (ext z ρ)))))
        truthTag.lift.lift.lift.lift ↔ sat (ext z ρ) truthTag := by
      rw [sat_lift,sat_lift,sat_lift,sat_lift]
    refine and_congr (and_congr ?_ Iff.rfl) ?_
    · simp only [sat,val_lift] <;> rfl
    · exact and_congr (imp_congr tag Iff.rfl) (imp_congr (not_congr tag) Iff.rfl)
  obtain ⟨⟨hx,r⟩,yes,no⟩ := (unpack y).mp h
  apply (unpack (bot M)).mpr
  obtain ⟨p,hp,_⟩ := (source.range_spec ..).mp r
  have atBot : sat (ext (bot M) (ext z ρ)) source.range := by
    apply (source.range_spec ..).mpr
    refine ⟨p,hp,?_⟩
    change sat _ (cellBelow (.var 0) (.var 1))
    exact number_below _ _ _ (num 0) rfl
  exact ⟨⟨hx,atBot⟩,fun htag => visitBot ρ z k x y t (yes htag),
    fun htag => (nr (readRecord ρ z k x y t (no htag))).elim⟩

theorem edgeBot (ρ : Fin 8 → M) (y z : M)
    (h : sat (ext y (ext z ρ)) edge) : sat (ext (bot M) (ext z ρ)) edge := by
  rw [edge, sat_and] at h ⊢
  constructor
  · intro recZ
    have old := h.1 ((sat_lift ..).mpr ((sat_lift ..).mp recZ))
    rw [sat_and,sat_lift] at old ⊢
    exact ⟨cutBot ρ y z old.1,old.2⟩
  · intro miss
    have no : ¬ sat (ext z ρ) q.record := fun hz => miss ((sat_lift ..).mpr hz)
    have out := h.2 (fun hz => no ((sat_lift ..).mp hz))
    change ¬ sat (ext (bot M) (ext z ρ)) numeric →
      sat (ext (bot M) (ext z ρ)) (source.query.read.sub source.args)
    intro nonnum
    have neg : ¬ sat (ext y (ext z ρ)) numeric := by
      intro numY
      obtain ⟨u,v,_,ez,hu⟩ := (numeric_spec ..).mp numY
      exact nonnum ((numeric_spec ρ (bot M) z).mpr ⟨num 0,v,rfl,ez,lt_of_le_of_lt (zero_le u) hu⟩)
    apply (source.apply_args ..).mpr
    exact readBot ρ z _ _ y no ((source.apply_args ..).mp (out neg))

end LTF.LA34
