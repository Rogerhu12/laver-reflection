import LTF.RULES.RankTail

/-! Structural closure of the strictly filtered finite-mask clauses.
These lemmas preserve the actual support and challenge conditions.
They do not assert nonempty logical completion, consistency, or
generalization for the new masks. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open RankSlice (Family Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {h b k p s u v a d c e bound : M} {P : Prop}

theorem weakenBound (source : Mask h b p s) (small : le k b) : Mask h k p s := by
  intro c e hit
  obtain ⟨formed,leaf,atoms,bind⟩ := source c e hit
  refine ⟨formed,leaf,atoms,?_⟩
  intro i a r equal degree
  exact ⟨fun yes x allowed => (bind i a r equal degree).1 yes x
    (allowed.imp_left (fun low => lt_of_lt_of_le low small)),
    (bind i a r equal degree).2⟩

/-- Each retained root has degree below the outer slice. Its own
strict body slice is therefore unchanged by this operation. -/
theorem Mask.clip (source : Mask h b p s)
    (left : Slice p bound u) (right : Slice s bound v) : Mask h b u v := by
  intro c e hit
  have selected : Family bound c := hit.elim left.member right.member
  have pos : mark u c e → mark p c e := left.forget
  have neg : mark v c e → mark s c e := right.forget
  obtain ⟨formed,leaf,atoms,bind⟩ := source c e (hit.imp pos neg)
  refine ⟨formed,leaf,?_,?_⟩
  · intro i j x y hx hy
    have old := atoms i j x y hx hy
    exact ⟨fun equal => ⟨fun yes => (old.1 equal).1 (pos yes),
        fun no => (old.1 equal).2 (neg no)⟩,
      fun equal => ⟨fun yes => (old.2 equal).1 (pos yes),
        fun no => (old.2 equal).2 (neg no)⟩⟩
  · intro i a r equal degree
    obtain ⟨_,q,rank,lower⟩ := selected
    have small : le r bound := .inl (KeyDegree.unique rank degree ▸ lower)
    constructor
    · intro yes x allowed domain
      obtain ⟨z,next,body⟩ := (bind i a r equal degree).1 (pos yes) x allowed domain
      exact ⟨z,next,body.clip left right small⟩
    · intro no
      obtain ⟨x,domain,allowed,z,next,body⟩ := (bind i a r equal degree).2 (neg no)
      exact ⟨x,domain,allowed,z,next,body.clip left right small⟩

private theorem joinAssertions (ha : mark a c e ↔ mark p c e ∨ mark u c e)
    (hd : mark d c e ↔ mark s c e ∨ mark v c e)
    (left : mark p c e ∨ mark s c e → Free.Asserts p s c e P)
    (right : mark u c e ∨ mark v c e → Free.Asserts u v c e P) :
    Free.Asserts a d c e P := by
  constructor
  · intro yes
    exact (ha.mp yes).elim (fun hit => (left (.inl hit)).1 hit)
      (fun hit => (right (.inl hit)).1 hit)
  · intro no
    exact (hd.mp no).elim (fun hit => (left (.inr hit)).2 hit)
      (fun hit => (right (.inr hit)).2 hit)

theorem merge (first : Mask h b p s) (second : Mask h b u v) :
    ∃ a d, Mask h b a d ∧ Free.Includes p s a d ∧ Free.Includes u v a d := by
  obtain ⟨a,ha⟩ := Join.combine p u
  obtain ⟨d,hd⟩ := Join.combine s v
  have left : Free.Includes p s a d :=
    ⟨fun c e hit => (ha c e).mpr (.inl hit),
      fun c e hit => (hd c e).mpr (.inl hit)⟩
  have right : Free.Includes u v a d :=
    ⟨fun c e hit => (ha c e).mpr (.inr hit),
      fun c e hit => (hd c e).mpr (.inr hit)⟩
  refine ⟨a,d,?_,left,right⟩
  intro c e own
  have source : (mark p c e ∨ mark s c e) ∨ (mark u c e ∨ mark v c e) := by
    rcases own with yes | no
    · exact ((ha c e).mp yes).elim (fun hit => .inl (.inl hit))
        (fun hit => .inr (.inl hit))
    · exact ((hd c e).mp no).elim (fun hit => .inl (.inr hit))
        (fun hit => .inr (.inr hit))
  refine ⟨source.elim first.formed second.formed,
    source.elim first.leaf second.leaf,?_,?_⟩
  · intro i j x y hx hy
    constructor
    · intro equal
      exact joinAssertions (ha c e) (hd c e)
        (fun hit => ((first c e hit).2.2.1 i j x y hx hy).1 equal)
        (fun hit => ((second c e hit).2.2.1 i j x y hx hy).1 equal)
    · intro equal
      exact joinAssertions (ha c e) (hd c e)
        (fun hit => ((first c e hit).2.2.1 i j x y hx hy).2 equal)
        (fun hit => ((second c e hit).2.2.1 i j x y hx hy).2 equal)
  · intro i body r equal degree
    constructor
    · intro yes x allowed domain
      rcases (ha c e).mp yes with hit | hit
      · obtain ⟨z,next,forced⟩ :=
          ((first c e (.inl hit)).2.2.2 i body r equal degree).1 hit x allowed domain
        exact ⟨z,next,forced.mono left⟩
      · obtain ⟨z,next,forced⟩ :=
          ((second c e (.inl hit)).2.2.2 i body r equal degree).1 hit x allowed domain
        exact ⟨z,next,forced.mono right⟩
    · intro no
      rcases (hd c e).mp no with hit | hit
      · obtain ⟨x,domain,allowed,z,next,forced⟩ :=
          ((first c e (.inr hit)).2.2.2 i body r equal degree).2 hit
        exact ⟨x,domain,allowed,z,next,forced.mono left⟩
      · obtain ⟨x,domain,allowed,z,next,forced⟩ :=
          ((second c e (.inr hit)).2.2.2 i body r equal degree).2 hit
        exact ⟨x,domain,allowed,z,next,forced.mono right⟩

theorem Mask.empty (h b : M) : Mask h b (num 0) (num 0) := by
  intro c e hit
  exact hit.elim (fun yes => (not_lt_zero _ (Names.bit_lt yes)).elim)
    (fun no => (not_lt_zero _ (Names.bit_lt no)).elim)

/-- An original mask whose asserted sources are WF embeds using
the proved lower-degree locality of original Boolean forcing. -/
theorem ofOriginal (source : Free.Mask (names h) (chart selector) b p s)
    (formed : ∀ c e, mark p c e ∨ mark s c e → WF c) : Mask h b p s := by
  intro c e hit
  obtain ⟨leaf,atoms,bind⟩ := source c e hit
  refine ⟨formed c e hit,leaf,atoms,?_⟩
  intro i a r equal degree
  have wf : WF a := NormImages.wfAll (equal ▸ formed c e hit)
  obtain ⟨q,child⟩ := KeyDegree.total a
  have member : Family r a :=
    ⟨wf,q,child,KeyDegree.forallBody wf (equal ▸ degree) child⟩
  constructor
  · intro yes x allowed domain
    obtain ⟨z,next,body⟩ := (bind i a equal).1 yes x allowed domain
    exact ⟨z,next,TailForces.fromOriginal source member body⟩
  · intro no
    obtain ⟨x,domain,allowed,z,next,body⟩ := (bind i a equal).2 no
    exact ⟨x,domain,allowed,z,next,TailForces.fromOriginal source member body⟩

#print axioms weakenBound
#print axioms Mask.clip
#print axioms merge
#print axioms ofOriginal
end LTF.RULES.RankTail
