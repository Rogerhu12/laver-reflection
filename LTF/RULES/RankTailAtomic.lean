import LTF.RULES.RankTailOriginal
import LTF.A.Numerals

/-! An actual nonempty base for strict-tail completion. Every atomic
support is an original persistent mask, at every challenge, so the
proved checked-table construction applies. The concrete degree cut
16 contains no universal leaf; this is a bound on the real degree
graph, not a convention treating degrees as syntactic depths. -/
namespace LTF.RULES.RankTail
open Laver.Arith (Term)
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open KeyDegree (Degree)
open RankSlice (Family Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {h b k p s u v c e r : M}

def AtomicSupport (p s : M) :=
  ∀ c e, mark p c e ∨ mark s c e →
    ∃ i j, c = atom 0 i j ∨ c = atom 1 i j

theorem atomicOriginal (source : Mask h b p s) (onlyAtoms : AtomicSupport p s) (k : M) :
    Free.Mask (names h) (chart selector) k p s := by
  intro c e hit
  have row := source c e hit
  refine ⟨row.2.1,row.2.2.1,?_⟩
  intro i a universal
  obtain ⟨x,y,equal | equal⟩ := onlyAtoms c e hit
  · have clash : (0 : Nat) = 4 := num_inj.mp (pair_inj (equal.symm.trans universal)).1
    cases clash
  · have clash : (1 : Nat) = 4 := num_inj.mp (pair_inj (equal.symm.trans universal)).1
    cases clash

theorem atomicOriginalLive (source : Mask h b p s) (onlyAtoms : AtomicSupport p s) :
    Stable.Live (names h) (chart selector) p s := by
  intro k
  exact ⟨p,s,atomicOriginal source onlyAtoms k,
    ⟨fun _ _ hit => hit,fun _ _ hit => hit⟩⟩

theorem atomicComplete (source : Mask h b p s) (onlyAtoms : AtomicSupport p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, CheckedTables.Family p s e cut t :=
  CheckedTables.inhabited (atomicOriginalLive source onlyAtoms) admitted cut

/-- This exclusion needs no admissibility assumption: both atomic
rows read exactly the same actual lookup values. -/
theorem atomicConflict (first : Mask h b p s) (second : Mask h k u v)
    (shape : ∃ i j, c = atom 0 i j ∨ c = atom 1 i j)
    (positive : mark p c e) (negative : mark v c e) : False := by
  obtain ⟨i,j,equal | equal⟩ := shape
  · obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
    obtain ⟨y,hy⟩ := Diagonal.existsLookup e j
    have yes := (((first c e (.inl positive)).2.2.1 i j x y hx hy).1 equal).1 positive
    exact (((second c e (.inr negative)).2.2.1 i j x y hx hy).1 equal).2 negative yes
  · obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
    obtain ⟨y,hy⟩ := Diagonal.existsLookup e j
    have yes := (((first c e (.inl positive)).2.2.1 i j x y hx hy).2 equal).1 positive
    exact (((second c e (.inr negative)).2.2.1 i j x y hx hy).2 equal).2 negative yes

private theorem universalCodeLower (i a : M) : le (num 16) (atom 4 i a) := by
  have unit : mul (pow (num 2) (num 4)) (num 1) = (num 16 : M) := by
    exact sound (A.Outer.norm
      (.mul (.pow (.num 2) (.num 4)) (.num 1) : Term 0)) Fin.elim0
  have bound := mul_le_mul_left
    (le_add_left (mul (num 2) (pair i (pair a (num 0)))) (num 1))
    (pow (num 2) (num 4))
  change le (mul (pow (num 2) (num 4)) (num 1)) (atom 4 i a) at bound
  rw [unit] at bound
  exact bound

theorem universalDegreeLower {i a : M} (degree : Degree (atom 4 i a) r) :
    le (num 16) r := by
  obtain ⟨scope,body,rfl,_,_⟩ := Norm.Graph.all degree
  exact universalCodeLower i body

theorem belowAtomic (source : Mask h b p s)
    (below : ∀ c e, mark p c e ∨ mark s c e → Family (num 16) c) :
    AtomicSupport p s := by
  intro c e hit
  obtain ⟨i,a,eq | eq | eq⟩ := source.leaf hit
  · exact ⟨i,a,.inl eq⟩
  · exact ⟨i,a,.inr eq⟩
  · obtain ⟨_,r,degree,small⟩ := below c e hit
    have lower := universalDegreeLower (eq ▸ degree)
    exact (lt_irrefl (num 16) (lt_of_le_of_lt lower small)).elim

/-- This is an actual new-mask completion base, including all six
checked-table fields. The arbitrary internal table cutoff remains
unrestricted. -/
theorem lowComplete (source : Mask h b p s)
    (below : ∀ c e, mark p c e ∨ mark s c e → Family (num 16) c)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, CheckedTables.Family p s e cut t :=
  atomicComplete source (belowAtomic source below) admitted cut

theorem clippedComplete (source : Mask h b p s)
    (left : Slice p (num 16) u) (right : Slice s (num 16) v)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, CheckedTables.Family u v e cut t :=
  lowComplete (source.clip left right)
    (fun _ _ hit => hit.elim left.member right.member) admitted cut

theorem lowConflict (first : Mask h b p s) (second : Mask h k u v)
    (below : ∀ c e, mark p c e ∨ mark s c e → Family (num 16) c)
    (positive : mark p c e) (negative : mark v c e) : False :=
  atomicConflict first second (belowAtomic first below c e (.inl positive)) positive negative

#print axioms atomicComplete
#print axioms atomicConflict
#print axioms universalDegreeLower
#print axioms lowComplete
#print axioms clippedComplete
end LTF.RULES.RankTail
