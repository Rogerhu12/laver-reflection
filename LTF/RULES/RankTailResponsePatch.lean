import LTF.RULES.RankTailAuxiliaryExclusion
import LTF.RULES.RankTailTableCode
import LTF.RULES.RankTailWindowRecode

/-! The window candidate is constructed from the actual response
table, including its atomic correctness and its exact strict slices.
The subsequent recoding preserves both source signs; logical closure
of the changed reading is not asserted in this construction. -/
namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r p s u v cut t plan n seed start bottom : M}

/-- Every protected source lies in the actual R-slice and in the
table's query prefix. Its coded truth value is therefore obtained
from a real signed assertion of that same table. -/
theorem responseCandidate
    (source : Mask h cut p s)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (table : GlobalFiniteTable h u v cut t) (atoms : TableAtoms h cut t)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (inside : le r n) (atBottom : Lookup plan (num 0) bottom)
    (room : le bottom cut) :
    ∃ bound z, Candidate h p s plan r bound z ∧
      (∀ c e key, lt (pair c e) cut →
        Key.Graph (num 0) e c key → lt key bound) ∧
      ∀ c e, WF c → Assignment.Admissible (names h) e →
        lt (pair c e) cut →
        (Truncate.Read (Terminal z) c e ↔ mark t c e) := by
  obtain ⟨bound,keys⟩ := Key.pointBound cut
  obtain ⟨z,small,_,matching⟩ := encodeAtBound keys table atoms
  refine ⟨bound,z,⟨small,?_,?_⟩,keys,matching⟩
  · intro key origin
    obtain ⟨c,e,q,window,marked,wf,typed,degree,lower,read,point,graph⟩ := origin
    have qInside : le q n := le_trans (.inl lower) inside
    have smallPoint : lt (pair c e) cut :=
      lt_of_lt_of_le point (le_trans (built.belowFirst qInside read atBottom) room)
    have actual : mark u c e := left.keeps ⟨wf,q,degree,lower⟩ marked
    have yes := (table.asserts typed smallPoint).1 actual
    exact (readLeaf (source.leaf (.inl marked)) graph).mp
      ((matching c e wf typed smallPoint).mpr yes)
  · intro key origin denied
    obtain ⟨c,e,q,window,marked,wf,typed,degree,lower,read,point,graph⟩ := origin
    have qInside : le q n := le_trans (.inl lower) inside
    have smallPoint : lt (pair c e) cut :=
      lt_of_lt_of_le point (le_trans (built.belowFirst qInside read atBottom) room)
    have actual : mark v c e := right.keeps ⟨wf,q,degree,lower⟩ marked
    have yes := (matching c e wf typed smallPoint).mp
      ((readLeaf (source.leaf (.inr marked)) graph).mpr denied)
    exact (table.asserts typed smallPoint).2 actual yes

/-- The same actual response now gives the old and the patched
members of the very same finite candidate universe. The new negative
source obligation is discharged by the bounded auxiliary exclusion. -/
theorem responseRecode
    {i body env chosen degree : M}
    (source : Mask h cut p s)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (table : GlobalFiniteTable h u v cut t) (atoms : TableAtoms h cut t)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (inside : le r n) (atBottom : Lookup plan (num 0) bottom)
    (room : le bottom cut)
    (safe : ResponsePrefixes.NoNegativeBelow h bottom s chosen)
    (root : Key.Graph (num 0) env (atom 4 i body) chosen)
    (rank : Degree (atom 4 i body) degree)
    (rootSmall : lt (pair (atom 4 i body) env) cut) :
    ∃ bound old fresh, Candidate h p s plan r bound old ∧
      Candidate h p s plan r bound fresh ∧
      (∀ c e, WF c → Assignment.Admissible (names h) e →
        lt (pair c e) cut →
        (Truncate.Read (Terminal old) c e ↔ mark t c e)) ∧
      ∀ key, Terminal fresh key ↔
        WindowPatch.Terminal (Terminal old) h p plan r degree chosen key := by
  obtain ⟨bound,old,candidate,keys,matching⟩ :=
    responseCandidate source left right table atoms built inside atBottom room
  have excluded : ¬ Windows.Source h s plan r chosen :=
    safe.noWindowSource built inside atBottom root rank
  obtain ⟨fresh,repaired,reads⟩ := candidate.windowRecode
    (Truncate.universalKey root) (keys _ _ _ rootSmall root) excluded (r := degree)
  exact ⟨bound,old,fresh,candidate,repaired,matching,reads⟩

#print axioms responseCandidate
#print axioms responseRecode
end LTF.RULES.RankTail.Coded
