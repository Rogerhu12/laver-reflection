import LTF.RULES.RankTailZeroJoint
import LTF.RULES.RankTailResponseComplete

/-! The all-false universal reading also completes an original seed
whose later response has auxiliary positive universals. Only the seed's
positive assertions must be atomic. One actual response at challenge
zero supplies the atom signs and the shapes of the negative sources. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s seedP seedS : M}

theorem Mask.atomicPositiveSeedJoint (source : Mask h b p s)
    (keep : Free.Includes seedP seedS p s)
    (onlyAtomic : ∀ c e, mark seedP c e → AtomicPrefix.Atomic c)
    (cut : M) :
    ∃ t, GlobalFiniteTable h seedP seedS cut t ∧ Coded.TableAtoms h cut t ∧
      ∀ i body e, lt (pair (atom 4 i body) e) cut →
        ¬ mark t (atom 4 i body) e := by
  have empty (c e : M) : ¬ mark (num 0) c e :=
    fun hit => not_lt_zero _ (Names.bit_lt hit)
  have emptyMask : Mask h (num 0) (num 0) (num 0) := by
    intro c e hit
    exact (hit.elim (empty c e) (empty c e)).elim
  obtain ⟨t,table,atoms,universals⟩ := Coded.zeroJoint emptyMask
    (fun c e hit => (empty c e hit).elim) cut
  refine ⟨t,table.withSigns ?_,atoms,universals⟩
  intro c e admitted point
  constructor
  · intro marked
    have actual := keep.1 c e marked
    obtain ⟨i,j,equal | equal⟩ := onlyAtomic c e marked
    · subst c
      obtain ⟨x,left⟩ := Diagonal.existsLookup e i
      obtain ⟨y,right⟩ := Diagonal.existsLookup e j
      exact ((atoms i j e x y admitted left right).1 point).mpr
        ((((source _ e (.inl actual)).2.2.1 i j x y left right).1 rfl).1 actual)
    · subst c
      obtain ⟨x,left⟩ := Diagonal.existsLookup e i
      obtain ⟨y,right⟩ := Diagonal.existsLookup e j
      exact ((atoms i j e x y admitted left right).2 point).mpr
        ((((source _ e (.inl actual)).2.2.1 i j x y left right).2 rfl).1 actual)
  · intro marked yes
    have actual := keep.2 c e marked
    obtain ⟨i,j,equal | equal | equal⟩ := source.leaf (.inr actual)
    · subst c
      obtain ⟨x,left⟩ := Diagonal.existsLookup e i
      obtain ⟨y,right⟩ := Diagonal.existsLookup e j
      exact (((source _ e (.inr actual)).2.2.1 i j x y left right).1 rfl).2 actual
        (((atoms i j e x y admitted left right).1 point).mp yes)
    · subst c
      obtain ⟨x,left⟩ := Diagonal.existsLookup e i
      obtain ⟨y,right⟩ := Diagonal.existsLookup e j
      exact (((source _ e (.inr actual)).2.2.1 i j x y left right).2 rfl).2 actual
        (((atoms i j e x y admitted left right).2 point).mp yes)
    · subst c
      exact universals i j e point yes

/-- The degree of a negative seed or a future auxiliary source is
unrestricted. The conclusion supplies every original raw logical row. -/
theorem Live.atomicPositiveJoint (live : Live h p s)
    (onlyAtomic : ∀ c e, mark p c e → AtomicPrefix.Atomic c) (cut : M) :
    ∃ t, GlobalFiniteTable h p s cut t ∧ Coded.TableAtoms h cut t := by
  obtain ⟨a,d,source,keep⟩ := live (num 0)
  obtain ⟨t,table,atoms,_⟩ := source.atomicPositiveSeedJoint keep onlyAtomic cut
  exact ⟨t,table,atoms⟩

theorem Live.negativeJoint (live : Live h (num 0) s) (cut : M) :
    ∃ t, GlobalFiniteTable h (num 0) s cut t ∧ Coded.TableAtoms h cut t :=
  live.atomicPositiveJoint (fun _ _ hit => (not_lt_zero _ (Names.bit_lt hit)).elim) cut

#print axioms Mask.atomicPositiveSeedJoint
#print axioms Live.atomicPositiveJoint
#print axioms Live.negativeJoint
end LTF.RULES.RankTail
