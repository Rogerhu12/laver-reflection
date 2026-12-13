import LTF.LA5.Record
import LTF.LA5.Visit

namespace LTF.LA5
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.D.Internal.Supply (hide)
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (number_below truthTag reading visit cellBelow orbit sat_read)
open LaverReflection (slot someF both)

set_option maxRecDepth 8192
set_option maxHeartbeats 220000

variable {M : Type} [Ops M]

variable [IsPA M]

omit [IsPA M] in
private theorem replaceVisit (ρ : Fin 8 → M) (z k a x t y : M)
    (neg : ¬sat (ext z ρ) q.record)
    (h : sat (ext t (ext x (ext a (ext k (ext z ρ))))) source.visit) :
    sat (ext t (ext y (ext a (ext k (ext z ρ))))) source.visit := by
  change sat (ext t (ext x (ext a (ext k (ext z ρ))))) (reading E.Coded.readAt) at h
  change sat (ext t (ext y (ext a (ext k (ext z ρ))))) (reading E.Coded.readAt)
  simp only [reading,sat_and,sat_lift,sat] at h ⊢
  by_cases tag : sat (ext z ρ) truthTag
  · exact ⟨fun _ => sameVisit _ t x y (h.1 tag),fun h' => (h' tag).elim⟩
  · exact (neg (isRecord ρ z k a x t (h.2 tag))).elim

theorem outsideRoot (ρ : Fin 8 → M) (x z : M)
    (neg : ¬sat (ext z ρ) q.record) (h : sat (ext x (ext z ρ)) outside) :
    sat (ext rootName (ext z ρ)) outside := by
  change sat (ext x (ext z ρ)) source.edge at h
  change sat (ext rootName (ext z ρ)) source.edge
  rw [G.UnitPA.Data.edge,sat,sat,source.apply_args] at h ⊢
  by_cases hx : sat (ext x (ext z ρ)) numeric
  · obtain ⟨u,v,_,eq,uv⟩ := (numeric_spec ρ x z).mp hx
    exact fun ne => (ne ((numeric_spec ρ rootName z).mpr
      ⟨num 0,v,rfl,eq,lt_of_le_of_lt (zero_le u) uv⟩)).elim
  intro _
  have read := h hx
  have ran := source.answer_domain ρ _ _ _ _ read
  obtain ⟨p,hp,_⟩ := (source.range_spec ρ x z).mp ran
  have ran' : sat (ext rootName (ext z ρ)) source.range :=
    (source.range_spec ρ rootName z).mpr ⟨p,hp,
      number_below (ext rootName (ext p ρ)) (.var 0) (.var 1) (num 0) rfl⟩
  let k := val ρ source.start
  let a := val ρ G.UnitPA.Data.zero
  let t := val (ext x (ext a (ext k (ext z ρ)))) source.query.answer
  rw [I.Query.read,sat_inst] at read ⊢
  change sat (ext t (ext x (ext a (ext k (ext z ρ)))))
    (.and source.query.inRange.lift source.visit) at read
  change sat (ext t (ext rootName (ext a (ext k (ext z ρ)))))
    (.and source.query.inRange.lift source.visit)
  rw [sat_and,sat_lift] at read ⊢
  refine ⟨?_,replaceVisit ρ z k a x t rootName neg read.2⟩
  change sat _ (.and (.eq (.var 1) G.UnitPA.Data.zero.lift.lift.lift.lift)
    (F.Internal.skip (F.Internal.skip source.range)))
  rw [sat_and,I.sat_skip,I.sat_skip]
  exact ⟨rfl,ran'⟩

end LTF.LA5
