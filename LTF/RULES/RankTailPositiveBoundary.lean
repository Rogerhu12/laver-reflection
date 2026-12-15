import LTF.RULES.RankTailNegativeLift
import LTF.RULES.RankTailZeroSeed
import LTF.RULES.RankTailResponseComplete

/-! Exact completion with a bound only on the original positive seed.
The actual response family and its fixed prefix are unchanged. High
negative sources are handled by strict truncation after the original
highest positive bits have been supplied. -/
namespace LTF.RULES.RankTail.ResponsePrefixes
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {h r p s cut t : M}

theorem positiveBoundarySigns
    (stable : ExtendibleTables.Extendible (Family h r p s) cut t)
    (seed : Live h p s) (large : le (num 16) r)
    (upper : ∀ c e, mark p c e → RankSlice.Family (S r) c)
    (top : TopPositive h r p cut t) :
    ∀ c e, Assignment.Admissible (names h) e → lt (pair c e) cut →
      mark p c e → mark t c e := by
  intro c e admitted small marked
  obtain ⟨formed,degree,rank,below⟩ := upper c e marked
  rcases lt_succ.mp below with lower | equal
  · exact belowPositive stable marked ⟨formed,degree,rank,lower⟩ admitted small
  · subst degree
    obtain ⟨i,a,shape | shape | shape⟩ := seed.leaf (.inl marked)
    · exact belowPositive stable marked
        ((AtomicPrefix.family ⟨i,a,.inl shape⟩).mono large) admitted small
    · exact belowPositive stable marked
        ((AtomicPrefix.family ⟨i,a,.inr shape⟩).mono large) admitted small
    · subst c
      exact top i a e marked rank admitted small

theorem negativeBoundarySigns {v : M}
    (stable : ExtendibleTables.Extendible (Family h r p s) cut t)
    (seed : Live h p s) (large : le (num 16) r)
    (right : RankSlice.Slice s (S r) v) :
    ∀ c e, Assignment.Admissible (names h) e → lt (pair c e) cut →
      mark v c e → ¬ mark t c e := by
  intro c e admitted small marked
  have original := right.forget marked
  obtain ⟨formed,degree,rank,below⟩ := right.member marked
  obtain ⟨i,a,shape | shape | shape⟩ := seed.leaf (.inr original)
  · exact belowNegative stable original
      ((AtomicPrefix.family ⟨i,a,.inl shape⟩).mono large) admitted small
  · exact belowNegative stable original
      ((AtomicPrefix.family ⟨i,a,.inr shape⟩).mono large) admitted small
  · subst c
    exact negativeUniversal stable original rank (lt_succ.mp below) admitted small

/-- The supplied top bits are the only positive input. Arbitrarily
high negative seed sources do not change the chosen response family. -/
theorem restorePositiveBoundary
    (stable : ExtendibleTables.Extendible (Family h r p s) cut t)
    (atoms : Coded.TableAtoms h cut t)
    (seed : Live h p s) (large : le (num 16) r)
    (upper : ∀ c e, mark p c e → RankSlice.Family (S r) c)
    (top : TopPositive h r p cut t) :
    ∃ fresh, GlobalFiniteTable h p s cut fresh ∧ Coded.TableAtoms h cut fresh ∧
      ∀ c e, Assignment.Admissible (names h) e → lt (pair c e) cut →
        RankBoolean.Hull (S r) c → (mark fresh c e ↔ mark t c e) := by
  obtain ⟨fresh,actual,matching⟩ := stable cut (le_refl cut)
  obtain ⟨a,b,u,v,_,_,_,_,table⟩ := actual
  have current : GlobalFiniteTable h u v cut t := table.matchPrefix matching.symm
  obtain ⟨lowNegative,right⟩ := RankSlice.clip s (S r)
  have lower : GlobalFiniteTable h p lowNegative cut t := by
    apply current.withSigns
    intro c e admitted small
    exact ⟨positiveBoundarySigns stable seed large upper top c e admitted small,
      negativeBoundarySigns stable seed large right c e admitted small⟩
  exact NegativeLift.restore
    (le_trans large (le_of_lt (lt_succ_self r))) upper
    (fun c e hit => seed.formed (.inr hit))
    (fun c e hit => seed.leaf (.inr hit)) right lower atoms

theorem Best.restorePositiveBoundary {columns levels : M}
    (best : Best h r p s cut columns levels t)
    (seed : Live h p s) (large : le (num 16) r)
    (upper : ∀ c e, mark p c e → RankSlice.Family (S r) c)
    (top : TopPositive h r p cut t) :
    ∃ fresh, GlobalFiniteTable h p s cut fresh ∧ Coded.TableAtoms h cut fresh ∧
      ∀ c e, Assignment.Admissible (names h) e → lt (pair c e) cut →
        RankBoolean.Hull (S r) c → (mark fresh c e ↔ mark t c e) :=
  _root_.LTF.RULES.RankTail.ResponsePrefixes.restorePositiveBoundary
    best.stable best.atoms.tableAtoms seed large upper top

#print axioms positiveBoundarySigns
#print axioms negativeBoundarySigns
#print axioms restorePositiveBoundary
#print axioms Best.restorePositiveBoundary
end LTF.RULES.RankTail.ResponsePrefixes

namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h r : M}

/-- This formulation bounds the positive seed only. Neither its
negative seed nor its future actual responses have a rank premise. -/
def PositiveJoint (h r : M) :=
  ∀ p s, Live h p s →
    (∀ c e, mark p c e → RankSlice.Family r c) →
    ∀ cut, ∃ t, GlobalFiniteTable h p s cut t

/-- The positive-only reformulation has exactly the original Joint
strength, including small internal ranks. It is not a weakened target. -/
theorem positiveJointIff : PositiveJoint h r ↔ Joint h r := by
  constructor
  · intro complete p s source cut
    exact complete p s source.live (fun c e hit => source.closed c e (.inl hit)) cut
  · intro joint p s source upper cut
    by_cases large : le (num 16) r
    · obtain ⟨t,table,_⟩ := NegativeLift.fromJoint source large upper joint cut
      exact ⟨t,table⟩
    · have atomic : ∀ c e, mark p c e → AtomicPrefix.Atomic c := by
        intro c e marked
        obtain ⟨i,a,shape | shape | shape⟩ := source.leaf (.inl marked)
        · exact ⟨i,a,.inl shape⟩
        · exact ⟨i,a,.inr shape⟩
        · obtain ⟨_,degree,rank,below⟩ := upper c e marked
          exact (large (le_trans (universalDegreeLower (shape ▸ rank))
            (le_of_lt below))).elim
      obtain ⟨t,table,_⟩ := source.atomicPositiveJoint atomic cut
      exact ⟨t,table⟩

theorem positiveJointDefined (h : M) : Definable (PositiveJoint h) := by
  have same : PositiveJoint h = Joint h :=
    funext fun r => propext positiveJointIff
  rw [same]
  exact jointDefined h

#print axioms positiveJointIff
#print axioms positiveJointDefined
end LTF.RULES.RankTail
