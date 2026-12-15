import LTF.TOP2.BranchLeastStage

/-!
# A duplicate of height at most two obstructs local extensionality

Every limit already contains a three-edge chain. Every relation
satisfying the power lower bound therefore admits both copies to its
last column. The actual history rule has the same consequence for
the last value, independently of the existence of a relation bound.
-/
namespace LTF.TOP2.Branch.Shadow
open LTF.B.ArithGraph (Entry)
open LTF.H6.Rank (Stage)
open InductiveRank (Bound LocalExt)
variable {α : Type} {r : α → α → Prop} {t P W x : α}

private theorem chain (lim : G.Limit r t) :
    ∃ i j k, r i j ∧ r j k ∧ r k t ∧ r i t ∧ r j t := by
  have ne : ∃ i, r i t := Classical.byContradiction
    (fun no => lim.2.1 (fun i h => no ⟨i,h⟩))
  obtain ⟨i,it⟩ := ne
  obtain ⟨j,jt,ij⟩ := lim.2.2 i it
  obtain ⟨k,kt,jk⟩ := lim.2.2 j jt
  exact ⟨i,j,k,ij,jk,kt,it,jt⟩

theorem lastEntry (lim : G.Limit r t) (big : Bound r t P)
    (small : ∀ y z q, r y x → r z y → ¬ r q z) : Entry r P t x := by
  obtain ⟨i,j,k,ij,jk,kt,_,jt⟩ := chain lim
  apply big t (.inr rfl) k kt x
  intro y hy
  apply big k (.inl kt) j jk y
  intro z hz
  exact big j (.inl jt) i ij z (fun q h => (small y z q hy hz h).elim)

theorem obstruction
    (dup : ∃ a b, a ≠ b ∧ (∀ y, r y a ↔ r y b) ∧
      (∀ y z q, r y b → r z y → ¬ r q z))
    (lim : G.Limit r t) (big : Bound r t P) (extn : LocalExt r t P) : False := by
  obtain ⟨a,b,ne,same,small⟩ := dup
  exact ne (extn a b (lastEntry lim big (fun y z q h => small y z q ((same y).mp h)))
    (lastEntry lim big small) same)

theorem lastValue (lim : G.Limit r t) (stage : Stage r t W)
    (small : ∀ y z q, r y x → r z y → ¬ r q z) : r x W := by
  obtain ⟨i,j,k,ij,jk,kt,it,jt⟩ := chain lim
  obtain ⟨D,H,succ,graph,top,rules⟩ := stage
  obtain ⟨I,ei,_⟩ := graph.2 i ((succ i).mpr (.inl it))
  obtain ⟨J,ej,_⟩ := graph.2 j ((succ j).mpr (.inl jt))
  obtain ⟨K,ek,_⟩ := graph.2 k ((succ k).mpr (.inl kt))
  refine (rules t W top x).mpr ⟨k,K,kt,ek,?_⟩
  intro y hy
  refine (rules k K ek y).mpr ⟨j,J,jk,ej,?_⟩
  intro z hz
  exact (rules j J ej z).mpr ⟨i,I,ij,ei,fun q h => (small y z q hy hz h).elim⟩

theorem duplicatesInStage
    (dup : ∃ a b, a ≠ b ∧ (∀ y, r y a ↔ r y b) ∧
      (∀ y z q, r y b → r z y → ¬ r q z))
    (lim : G.Limit r t) (stage : Stage r t W) :
    ∃ a b, r a W ∧ r b W ∧ a ≠ b ∧ ∀ y, r y a ↔ r y b := by
  obtain ⟨a,b,ne,same,small⟩ := dup
  exact ⟨a,b,lastValue lim stage (fun y z q h => small y z q ((same y).mp h)),
    lastValue lim stage small,ne,same⟩

#print axioms obstruction
#print axioms duplicatesInStage
end LTF.TOP2.Branch.Shadow
