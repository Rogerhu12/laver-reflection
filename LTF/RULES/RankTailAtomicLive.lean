import LTF.RULES.RankTailAtomic

/-! Atomic persistent seeds have genuine original persistence.
An extension is used only to read its atomic assertions. Additional
universal rows in that extension are not assumed absent and are not
copied into the original atomic support. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open RankSlice (Family Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s u v e : M}

private theorem atomicPull (extension : Mask h b u v)
    (onlyAtoms : AtomicSupport p s) (keep : Free.Includes p s u v) (k : M) :
    Free.Mask (names h) (chart selector) k p s := by
  intro c e hit
  have original := extension c e (hit.imp (keep.1 c e) (keep.2 c e))
  refine ⟨original.2.1,?_,?_⟩
  · intro i j x y hx hy
    have old := original.2.2.1 i j x y hx hy
    exact ⟨fun equal => ⟨fun yes => (old.1 equal).1 (keep.1 c e yes),
        fun no => (old.1 equal).2 (keep.2 c e no)⟩,
      fun equal => ⟨fun yes => (old.2 equal).1 (keep.1 c e yes),
        fun no => (old.2 equal).2 (keep.2 c e no)⟩⟩
  · intro i a universal
    obtain ⟨x,y,equal | equal⟩ := onlyAtoms c e hit
    · have clash : (0 : Nat) = 4 := num_inj.mp (pair_inj (equal.symm.trans universal)).1
      cases clash
    · have clash : (1 : Nat) = 4 := num_inj.mp (pair_inj (equal.symm.trans universal)).1
      cases clash

theorem Live.atomicOriginal (source : Live h p s) (onlyAtoms : AtomicSupport p s) :
    Stable.Live (names h) (chart selector) p s := by
  obtain ⟨u,v,extension,keep⟩ := source (num 0)
  intro k
  exact ⟨p,s,atomicPull extension onlyAtoms keep k,
    ⟨fun _ _ hit => hit,fun _ _ hit => hit⟩⟩

theorem Live.atomicComplete (source : Live h p s) (onlyAtoms : AtomicSupport p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, CheckedTables.Family p s e cut t :=
  CheckedTables.inhabited (source.atomicOriginal onlyAtoms) admitted cut

theorem Live.belowAtomic (source : Live h p s)
    (below : ∀ c e, mark p c e ∨ mark s c e → Family (num 16) c) :
    AtomicSupport p s := by
  intro c e hit
  obtain ⟨i,a,eq | eq | eq⟩ := source.leaf hit
  · exact ⟨i,a,.inl eq⟩
  · exact ⟨i,a,.inr eq⟩
  · obtain ⟨_,r,degree,small⟩ := below c e hit
    have lower := universalDegreeLower (eq ▸ degree)
    exact (lt_irrefl (num 16) (lt_of_le_of_lt lower small)).elim

theorem Live.lowComplete (source : Live h p s)
    (below : ∀ c e, mark p c e ∨ mark s c e → Family (num 16) c)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, CheckedTables.Family p s e cut t :=
  source.atomicComplete (source.belowAtomic below) admitted cut

theorem Live.clippedComplete (source : Live h p s)
    (left : Slice p (num 16) u) (right : Slice s (num 16) v)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, CheckedTables.Family u v e cut t :=
  (source.clip left right).lowComplete
    (fun _ _ hit => hit.elim left.member right.member) admitted cut

#print axioms Live.atomicOriginal
#print axioms Live.atomicComplete
#print axioms Live.clippedComplete
end LTF.RULES.RankTail
