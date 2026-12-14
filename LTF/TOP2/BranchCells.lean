import LTF.TOP2.BranchFinite
import LTF.H6.Bounded

/-!
# Atomic checks for the ordinal and bag interpretation

Only the two shapes used by the name table occur here. A bag member
has a strictly smaller arithmetic code. An ordinal member can only be
another ordinal, and the order on the two coordinates is strict.
These facts check the two directions of each membership test on one
assignment, without requiring any closure of this domain under ranks.
-/
namespace LTF.TOP2.Branch.Cells
open LTF.A.Model
open LTF.H6.Names (ord bag mem mem_bag mem_ord bag_ne_ord comparable)
variable {M : Type} [Ops M]

def Label (x : M) := (∃ i j, x = ord i j) ∨ ∃ t, x = bag t

variable [IsPA M] {x y t k : M}

private theorem smaller (h : mem x (bag t)) : lt x (bag t) :=
  lt_trans (LTF.H6.Names.bit_lt (mem_bag.mp h))
    (lt_trans (lt_of_le_of_lt (le_mul_of_pos_left zero_lt_two t) (lt_succ_self _))
      (fst_lt_pair ..))

theorem clash (a : Label x) (b : Label y) (h : mem x y) : ¬ mem y x := by
  intro g
  rcases a with ⟨i,j,rfl⟩|⟨m,rfl⟩
  · rcases b with ⟨r,s,rfl⟩|⟨n,rfl⟩
    · rcases comparable.mp h with l|⟨rfl,l⟩
      · rcases comparable.mp g with p|⟨rfl,_⟩
        · exact lt_asymm l p
        · exact lt_irrefl _ l
      · rcases comparable.mp g with p|⟨_,p⟩
        · exact lt_irrefl _ p
        · exact lt_asymm l p
    · obtain ⟨_,_,e,_⟩ := mem_ord.mp g
      exact bag_ne_ord e
  · rcases b with ⟨r,s,rfl⟩|⟨n,rfl⟩
    · obtain ⟨_,_,e,_⟩ := mem_ord.mp h
      exact bag_ne_ord e
    · exact lt_asymm (smaller h) (smaller g)

theorem low {j : Nat} (h : lt (atom j x y) k) : lt x k ∧ lt y k :=
  ⟨lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) h,
   lt_trans (lt_trans (snd_lt_pair ..) (snd_lt_pair ..)) h⟩

theorem checkAt {u : M} (f : M → M)
    (legal : ∀ i, lt i k → Label (f i))
    (eqAt : ∀ i j, lt (atom 0 i j) k → (bit u (atom 0 i j) ↔ f i = f j))
    (memAt : ∀ i j, lt (atom 1 i j) k → (bit u (atom 1 i j) ↔ mem (f i) (f j))) :
    Equalities k (bit u) ∧ AcyclicPair k (bit u) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact fun i h => (eqAt i i h).mpr rfl
  · exact fun i j a b h => (eqAt j i b).mpr ((eqAt i j a).mp h).symm
  · exact fun i j l a b c h g =>
      (eqAt i l c).mpr (((eqAt i j a).mp h).trans ((eqAt j l b).mp g))
  · intro i j l a b c h g
    apply (memAt j l c).mpr
    rw [← (eqAt i j a).mp h]
    exact (memAt i l b).mp g
  · intro i j l a b c h g
    apply (memAt l j c).mpr
    rw [← (eqAt i j a).mp h]
    exact (memAt l i b).mp g
  · intro i j a b h g
    exact clash (legal i (low a).1) (legal j (low a).2)
      ((memAt i j a).mp h) ((memAt j i b).mp g)

#print axioms clash
#print axioms checkAt
end LTF.TOP2.Branch.Cells
