import LTF.RULES.PaddingSigns
import LTF.RULES.LiveFinite
import LTF.RULES.RankPadding
import LTF.RULES.RankPersistent

/-! Exact fresh-padding images of a persistent support are persistent.
This concerns extensions at every challenge. The image itself is
not asserted to be a mask. -/
namespace LTF.RULES.LivePadding
open LTF.A.Model LTF.H6
open Choice (chart)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s j z q r c e f bound : M}

private theorem coordinateBounds (hit : mark p c e) (room : le p j) :
    lt c j ∧ le e j :=
  ⟨lt_of_lt_of_le (lt_trans (fst_lt_pair c e) (Names.bit_lt hit)) room,
    le_trans (.inl (lt_trans (snd_lt_pair c e) (Names.bit_lt hit))) room⟩

theorem positiveImage (source : Stable.Live (names h) (chart selector) p s)
    (image : KeyPadding.Image (KeyPadding.Eligible h) p j z q)
    (room : le p j) (positive : le (num 1) z) (nondefault : z ≠ num 1)
    (hit : mark q c f) :
    Free.Positive (names h) (chart selector) c f := by
  obtain ⟨e,old,⟨wf,_⟩,next⟩ := (image c f).mp hit
  have bounds := coordinateBounds old room
  have relation := PaddingOrder.initial bounds.2 nondefault next.1
  exact (PaddingSigns.preserve (h := h) wf bounds.1 positive relation).1
    (source.positive (Free.byPositive old))

theorem negativeImage (source : Stable.Live (names h) (chart selector) p s)
    (image : KeyPadding.Image (KeyPadding.Eligible h) s j z r)
    (room : le s j) (positive : le (num 1) z) (nondefault : z ≠ num 1)
    (hit : mark r c f) :
    Free.Negative (names h) (chart selector) c f := by
  obtain ⟨e,old,⟨wf,_⟩,next⟩ := (image c f).mp hit
  have bounds := coordinateBounds old room
  have relation := PaddingOrder.initial bounds.2 nondefault next.1
  exact (PaddingSigns.preserve (h := h) wf bounds.1 positive relation).2
    (source.negative (Free.byNegative old))

theorem ofImages (source : Stable.Live (names h) (chart selector) p s)
    (left : KeyPadding.Image (KeyPadding.Eligible h) p j z q)
    (right : KeyPadding.Image (KeyPadding.Eligible h) s j z r)
    (room : le (add p s) j) (positive : le (num 1) z) (nondefault : z ≠ num 1) :
    Stable.Live (names h) (chart selector) q r := by
  apply Stable.Finite.marked q r
  · intro c f hit
    rcases hit with yes | no
    · obtain ⟨e,old,_,_⟩ := (left c f).mp yes
      exact source.leaf (.inl old)
    · obtain ⟨e,old,_,_⟩ := (right c f).mp no
      exact source.leaf (.inr old)
  · exact fun _ _ hit => positiveImage source left
      (le_trans (le_add_right p s) room) positive nondefault hit
  · exact fun _ _ hit => negativeImage source right
      (le_trans (le_add_left p s) room) positive nondefault hit

theorem batch (source : Stable.Live (names h) (chart selector) p s)
    (i z : M) (domain : names h z) (positive : le (num 1) z)
    (nondefault : z ≠ num 1) :
    ∃ j q r, lt (add p s) j ∧ lt i j ∧
      KeyPadding.Image (KeyPadding.Eligible h) p j z q ∧
      KeyPadding.Image (KeyPadding.Eligible h) s j z r ∧
      KeyPadding.Preserves h p j z q ∧ KeyPadding.Preserves h s j z r ∧
      Stable.Live (names h) (chart selector) q r := by
  obtain ⟨j,q,r,above,binder,left,right,keepsLeft,keepsRight⟩ :=
    KeyPadding.batch h p s i z domain
  exact ⟨j,q,r,above,binder,left,right,keepsLeft,keepsRight,
    ofImages source left right (.inl above) positive nondefault⟩

/-- Filtering and padding yield actual mask extensions, all
restricted to the same lower-degree family. -/
theorem filteredBatch (source : Stable.Live (names h) (chart selector) p s)
    (bound i z : M) (domain : names h z) (positive : le (num 1) z)
    (nondefault : z ≠ num 1) :
    ∃ j q r, lt i j ∧
      RankPadding.Image h p bound j z q ∧ RankPadding.Image h s bound j z r ∧
      KeyPadding.Preserves h p j z q ∧ KeyPadding.Preserves h s j z r ∧
      RankPersistent.RankedLive (names h) (chart selector) bound q r := by
  obtain ⟨u,left⟩ := RankSlice.clip p bound
  obtain ⟨v,right⟩ := RankSlice.clip s bound
  have filtered : Stable.Live (names h) (chart selector) u v :=
    source.mono (RankSlice.includes left right)
  obtain ⟨j,q,r,_,fresh,pos,neg,presPos,presNeg,live⟩ :=
    batch filtered i z domain positive nondefault
  have originalPos := RankPadding.compose left pos
  have originalNeg := RankPadding.compose right neg
  have family : RankPersistent.Closed bound q r := by
    intro c f hit
    rcases hit with yes | no
    · obtain ⟨_,_,member,_,_⟩ := (originalPos c f).mp yes
      exact member
    · obtain ⟨_,_,member,_,_⟩ := (originalNeg c f).mp no
      exact member
  exact ⟨j,q,r,fresh,originalPos,originalNeg,
    RankPadding.preserves left presPos,RankPadding.preserves right presNeg,
    RankPersistent.fromClosed live family⟩

#print axioms ofImages
#print axioms batch
#print axioms filteredBatch
end LTF.RULES.LivePadding
