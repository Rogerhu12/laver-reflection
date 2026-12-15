import LTF.RULES.RankTailResponsePrefixes
import LTF.RULES.RankTailAtomicPrefix

/-! Extendible actual responses with correct atomic values.
A finite atomic support is added before the lower joint table is chosen.
The responding mask may change at later cuts, but the seed, old prefix
bits and actual atomic interpretation are retained. -/
namespace LTF.RULES.RankTail.AtomicResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k l t : M}

def AtomicTable (h cut t : M) :=
  ∀ c e, AtomicPrefix.Atomic c → Assignment.Admissible (names h) e →
    lt (pair c e) cut → (mark t c e ↔ AtomicPrefix.Value c e)

def Family (h r seedP seedS cut t : M) :=
  ResponsePrefixes.Family h r seedP seedS cut t ∧ AtomicTable h cut t

theorem atomicDefined (h : M) : Definable₂ (AtomicTable h) := by
  unfold Definable₂ AtomicTable
  apply dp_all
  apply dp_all
  exact dp_imp (app₁ AtomicPrefix.atomicDefined (dt_var 1))
    (dp_imp (SelfInner.admittedDef (dt_const h) (dt_var 0))
      (dp_imp (dp_lt (dt_pair (dt_var 1) (dt_var 0)) (dt_var 2))
        (dp_iff (dp_mark (dt_var 3) (dt_var 1) (dt_var 0))
          (app₂ AtomicPrefix.valueDefined (dt_var 1) (dt_var 0)))))

theorem familyDefined (h r seedP seedS : M) :
    Definable₂ (Family h r seedP seedS) := by
  unfold Definable₂ Family
  exact dp_and
    (app₂ (ResponsePrefixes.familyDefined h r seedP seedS) (dt_var 0) (dt_var 1))
    (app₂ (atomicDefined h) (dt_var 0) (dt_var 1))

theorem AtomicTable.restrict (source : AtomicTable h l t) (small : le k l) :
    AtomicTable h k t :=
  fun c e shape admitted point =>
    source c e shape admitted (lt_of_lt_of_le point small)

theorem AtomicTable.tableAtoms (source : AtomicTable h k t) :
    Coded.TableAtoms h k t := by
  intro i j e x y admitted left right
  constructor
  · intro small
    exact (source _ e ⟨i,j,.inl rfl⟩ admitted small).trans
      (Coded.equality (num 0) left right)
  · intro small
    exact (source _ e ⟨i,j,.inr rfl⟩ admitted small).trans
      (Coded.membership (num 0) left right)

theorem Family.restrict (good : Family h r seedP seedS l t) (small : le k l) :
    Family h r seedP seedS k t :=
  ⟨ResponsePrefixes.Family.restrict good.1 small,
    AtomicTable.restrict good.2 small⟩

theorem familyClosed (h r seedP seedS : M) :
    ExtendibleTables.Closed (Family h r seedP seedS) :=
  fun smaller good => Family.restrict good smaller

/-- The threshold is fixed before selecting the actual response.
The extra atomic support is itself a mask at that same challenge and
remains in the exact r-slices because its degrees are below 16. -/
theorem inhabited (seed : Live h seedP seedS) (joint : Joint h r)
    (large : le (num 16) r) (cut : M) :
    ∃ t, Family h r seedP seedS cut t := by
  obtain ⟨threshold,ready⟩ := joint.eventually cut
  obtain ⟨p,s,source,keep⟩ := seed (add threshold cut)
  obtain ⟨a,d,extended,more,atoms⟩ := AtomicPrefix.attachMask source cut
  obtain ⟨u,left⟩ := RankSlice.clip a r
  obtain ⟨v,right⟩ := RankSlice.clip d r
  obtain ⟨t,table⟩ := ready u v
    (weakenBound (extended.clip left right) (le_add_right threshold cut))
    (RankPersistent.closed left right)
  have seedKept : Free.Includes seedP seedS a d :=
    ⟨fun c e hit => more.1 c e (keep.1 c e hit),
      fun c e hit => more.2 c e (keep.2 c e hit)⟩
  refine ⟨t,⟨a,d,u,v,weakenBound extended (le_add_left threshold cut),
    seedKept,left,right,table⟩,?_⟩
  intro c e shape admitted small
  exact (atoms.slice left right large).read table admitted small shape

theorem complete (seed : Live h seedP seedS) (joint : Joint h r)
    (large : le (num 16) r) (initial : M) :
    ∃ t, Family h r seedP seedS initial t ∧
      ExtendibleTables.Extendible (Family h r seedP seedS) initial t :=
  ExtendibleTables.complete (familyDefined h r seedP seedS)
    (familyClosed h r seedP seedS) (inhabited seed joint large) initial

theorem boundedPrefix (seed : Live h seedP seedS) (joint : Joint h r)
    (large : le (num 16) r) (initial : M) :
    ∃ t, lt t (pow (num 2) initial) ∧
      ExtendibleTables.Extendible (Family h r seedP seedS) initial t :=
  ExtendibleTables.boundedPrefix (familyDefined h r seedP seedS)
    (familyClosed h r seedP seedS) (inhabited seed joint large) initial

/-- All existing actual-response consequences can be reused through
this forgetful map. The stronger family is the one used to select a
prefix; it is not reconstructed after that selection. -/
theorem toResponse
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t) :
    ExtendibleTables.Extendible (ResponsePrefixes.Family h r seedP seedS) k t :=
  stable.map (fun _ _ good => good.1)

theorem prefixAtoms
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t) :
    AtomicTable h k t := by
  obtain ⟨fresh,good,matching⟩ := stable k (le_refl k)
  intro c e shape admitted small
  exact (matching (pair c e) small).trans (good.2 c e shape admitted small)

/-- Every continuation gives an actual mask, its exact strict
slices, one joint table and correct atoms on that very same table. -/
theorem continueAt
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (requested : M) :
    ∃ cut fresh p s u v, le requested cut ∧ le k cut ∧
      Mask h cut p s ∧ Free.Includes seedP seedS p s ∧
      RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
      GlobalFiniteTable h u v cut fresh ∧ AtomicTable h cut fresh ∧
      ExtendibleTables.Prefix k t fresh ∧
      ExtendibleTables.Extendible (Family h r seedP seedS) cut fresh := by
  let cut := add k requested
  obtain ⟨fresh,good,matching,continued⟩ :=
    stable.extend (familyDefined h r seedP seedS) (familyClosed h r seedP seedS) cut
  obtain ⟨p,s,u,v,source,keep,left,right,table⟩ := good.1
  exact ⟨cut,fresh,p,s,u,v,le_add_left k requested,le_add_right k requested,
    source,keep,left,right,table,good.2,matching,continued⟩

#print axioms atomicDefined
#print axioms familyDefined
#print axioms inhabited
#print axioms boundedPrefix
#print axioms prefixAtoms
#print axioms continueAt
end LTF.RULES.RankTail.AtomicResponses
