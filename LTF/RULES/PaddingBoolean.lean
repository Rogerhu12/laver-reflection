import LTF.RULES.PaddingForces
import LTF.RULES.RankBoolean

/-! Exact padding preserves Boolean combinations of lower-degree
leaves even when the composite formula lies above that boundary. -/
namespace LTF.RULES.PaddingBoolean
open LTF.A.Model LTF.H6
open Choice (Next chart)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s u v bound j z q r c e f : M} {P : Prop}

theorem fromSlice (slice : RankSlice.Slice p bound u)
    (image : RankPadding.Image h p bound j z q) :
    KeyPadding.Image (KeyPadding.Eligible h) u j z q := by
  intro a target
  rw [image]
  constructor
  · rintro ⟨source,old,member,admitted,next⟩
    exact ⟨source,slice.keeps member old,⟨member.1,admitted⟩,next⟩
  · rintro ⟨source,old,⟨_,admitted⟩,next⟩
    exact ⟨source,slice.forget old,slice.member old,admitted,next⟩

theorem forces (source : Stable.Live (names h) (chart selector) p s)
    (left : RankPadding.Image h p bound j z q)
    (right : RankPadding.Image h s bound j z r)
    (member : RankBoolean.Hull bound c)
    (admitted : Assignment.Admissible (names h) e) (next : Next e j z f)
    (forced : Free.Forces p s c e P) : Free.Forces q r c f P := by
  obtain ⟨u,posSlice⟩ := RankSlice.clip p bound
  obtain ⟨v,negSlice⟩ := RankSlice.clip s bound
  have kept := RankBoolean.forces source posSlice negSlice member forced
  have formed : ∀ a, mark u a e ∨ mark v a e → LTF.LA2.Checker.WF a :=
    fun _ hit => hit.elim (fun own => (posSlice.member own).1)
      (fun own => (negSlice.member own).1)
  exact PaddingForces.forces (fromSlice posSlice left) (fromSlice negSlice right)
    formed admitted next kept

theorem certificate (source : Stable.Live (names h) (chart selector) p s)
    (left : RankPadding.Image h p bound j z q)
    (right : RankPadding.Image h s bound j z r)
    (target : RankPersistent.RankedLive (names h) (chart selector) bound q r)
    (member : RankBoolean.Hull bound c)
    (admitted : Assignment.Admissible (names h) e) (next : Next e j z f)
    (forced : Free.Forces p s c e P) (b : M) :
    ∃ u v, Free.Mask (names h) (chart selector) b u v ∧
      Free.Includes q r u v ∧ RankPersistent.Closed bound u v ∧
      Free.Forces u v c f P := by
  obtain ⟨u,v,mask,keep,family⟩ := target b
  exact ⟨u,v,mask,keep,family,
    (forces source left right member admitted next forced).mono keep⟩

#print axioms fromSlice
#print axioms forces
#print axioms certificate
end LTF.RULES.PaddingBoolean
