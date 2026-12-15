import LTF.RULES.RankSlice
import LTF.RULES.KeyPaddingBatch

/-! Structural support filtering precedes finite padding. The exact
source relation survives recoding, and a root excluded by its degree
remains absent at every target assignment. -/
namespace LTF.RULES.RankPadding
open LTF.A.Model LTF.H6
open Choice (Next)
open Tower (names)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s u v bound j z q r c e f : M}

def Image (h p bound j z q : M) :=
  ∀ c f, mark q c f ↔ ∃ e, mark p c e ∧ RankSlice.Family bound c ∧
    Assignment.Admissible (names h) e ∧ Next e j z f

theorem compose (slice : RankSlice.Slice p bound u)
    (padding : KeyPadding.Image (KeyPadding.Eligible h) u j z q) :
    Image h p bound j z q := by
  intro c f
  rw [padding]
  constructor
  · rintro ⟨e,hit,⟨_,admitted⟩,next⟩
    obtain ⟨old,member⟩ := (slice c e).mp hit
    exact ⟨e,old,member,admitted,next⟩
  · rintro ⟨e,old,member,admitted,next⟩
    exact ⟨e,slice.keeps member old,⟨member.1,admitted⟩,next⟩

theorem preserves (slice : RankSlice.Slice p bound u)
    (padding : KeyPadding.Preserves h u j z q) :
    KeyPadding.Preserves h p j z q := by
  intro c f hit
  obtain ⟨e,old,wf,source,next,target,keys,eligible⟩ := padding c f hit
  exact ⟨e,slice.forget old,wf,source,next,target,keys,eligible⟩

theorem rootExcluded (image : Image h p bound j z q) (root : Degree c bound) :
    ¬ mark q c f := by
  intro hit
  obtain ⟨_,_,⟨_,rank,graph,small⟩,_,_⟩ := (image c f).mp hit
  rw [KeyDegree.unique graph root] at small
  exact lt_irrefl _ small

/-- Both filtered supports are padded in one batch. The result
retains only actual lower-degree, admitted source entries. -/
theorem prepare (h p s bound i z : M) (domain : names h z) :
    ∃ j q r, lt i j ∧
      Image h p bound j z q ∧ Image h s bound j z r ∧
      KeyPadding.Preserves h p j z q ∧ KeyPadding.Preserves h s j z r := by
  obtain ⟨u,left⟩ := RankSlice.clip p bound
  obtain ⟨v,right⟩ := RankSlice.clip s bound
  obtain ⟨j,q,r,_,fresh,positive,negative,keepPositive,keepNegative⟩ :=
    KeyPadding.batch h u v i z domain
  exact ⟨j,q,r,fresh,compose left positive,compose right negative,
    preserves left keepPositive,preserves right keepNegative⟩

theorem forward (image : Image h p bound j z q)
    (hit : mark p c e) (member : RankSlice.Family bound c)
    (admitted : Assignment.Admissible (names h) e) :
    ∃ f, Next e j z f ∧ mark q c f := by
  obtain ⟨f,next⟩ := Choice.nextExists e j z
  exact ⟨f,next,(image c f).mpr ⟨e,hit,member,admitted,next⟩⟩

#print axioms prepare
#print axioms rootExcluded
#print axioms forward
end LTF.RULES.RankPadding
