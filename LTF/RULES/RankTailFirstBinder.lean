import LTF.RULES.RankTailAtomic

/-! The first genuinely quantified layer of a strict-tail mask.
A least asserted universal degree is selected internally. Its
strict support contains only atoms, whose actual checked completion
has already been constructed. Positive and negative root marks are
then compared at one common admissible update. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open KeyDegree (Degree)
open RankSlice (Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s u v i a e r : M}

def UniversalDegree (p s r : M) :=
  ∃ i a e, (mark p (atom 4 i a) e ∨ mark s (atom 4 i a) e) ∧
    Degree (atom 4 i a) r

def FirstBinder (p s r : M) :=
  ∀ i a e q, (mark p (atom 4 i a) e ∨ mark s (atom 4 i a) e) →
    Degree (atom 4 i a) q → le r q

theorem universalDegreeDefined (p s : M) : Definable (UniversalDegree p s) := by
  unfold Definable UniversalDegree atom
  repeat' first
    | apply app₂ KeyDegree.defined
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_and
    | apply dp_or
    | apply dp_ex

/-- The rank is chosen from actual asserted universal sources. -/
theorem firstBinderExists
    (hit : mark p (atom 4 i a) e ∨ mark s (atom 4 i a) e)
    (degree : Degree (atom 4 i a) r) :
    ∃ q, UniversalDegree p s q ∧ FirstBinder p s q := by
  obtain ⟨q,present,least⟩ :=
    Names.least (universalDegreeDefined p s) r ⟨i,a,e,hit,degree⟩
  refine ⟨q,present,?_⟩
  intro j body f rank asserted measured
  apply le_of_not_lt
  exact fun low => least rank low ⟨j,body,f,asserted,measured⟩

theorem firstBinderAtoms (source : Mask h b p s) (first : FirstBinder p s r)
    (left : Slice p r u) (right : Slice s r v) : AtomicSupport u v := by
  intro c f hit
  have original := hit.imp left.forget right.forget
  obtain ⟨j,body,eq | eq | eq⟩ := source.leaf original
  · exact ⟨j,body,.inl eq⟩
  · exact ⟨j,body,.inr eq⟩
  · have member := hit.elim left.member right.member
    obtain ⟨_,q,degree,small⟩ := member
    have lower := first j body f q (eq ▸ original) (eq ▸ degree)
    exact (not_lt_of_le lower small).elim

/-- This quantified conflict reduction consumes a proved atomic
completion, not an assumed lower-rank coherence predicate. -/
theorem firstBinderConflict (source : Mask h b p s) (first : FirstBinder p s r)
    (degree : Degree (atom 4 i a) r)
    (admitted : Assignment.Admissible (names h) e)
    (positive : mark p (atom 4 i a) e) (negative : mark s (atom 4 i a) e) : False := by
  obtain ⟨u,left⟩ := RankSlice.clip p r
  obtain ⟨v,right⟩ := RankSlice.clip s r
  have atomic := firstBinderAtoms source first left right
  have bind := (source (atom 4 i a) e (.inl positive)).2.2.2 i a r rfl degree
  obtain ⟨x,domain,selected,z,next,bad⟩ := bind.2 negative
  obtain ⟨z',next',good⟩ := bind.1 positive x (.inr selected) domain
  have same := Choice.nextUnique next' next
  have goodAt : TailForces p s r a z True := same ▸ good
  have validUpdate := Assignment.preserves admitted domain next.1
  obtain ⟨t,table⟩ := atomicComplete (source.clip left right) atomic validUpdate (S a)
  exact (bad.onSlice left right t table).mp
    ((goodAt.onSlice left right t table).mpr trivial)

/-- Every mask containing a universal has an actual least universal
layer; all its roots are separated at every admissible assignment. -/
theorem firstLayerSeparate (source : Mask h b p s)
    (hit : mark p (atom 4 i a) e ∨ mark s (atom 4 i a) e)
    (degree : Degree (atom 4 i a) r) :
    ∃ q, UniversalDegree p s q ∧
      ∀ j body f, Degree (atom 4 j body) q →
        Assignment.Admissible (names h) f →
        ¬ (mark p (atom 4 j body) f ∧ mark s (atom 4 j body) f) := by
  obtain ⟨q,present,first⟩ := firstBinderExists hit degree
  exact ⟨q,present,fun j body f measured admitted signs =>
    firstBinderConflict source first measured admitted signs.1 signs.2⟩

#print axioms firstBinderExists
#print axioms firstBinderConflict
#print axioms firstLayerSeparate
end LTF.RULES.RankTail
