import LTF.RULES.RankTailPrefixChoice
import LTF.RULES.ExtendibleProperties

/-! The true prefix maximum imposes a uniform finite obstruction on
all actual later atomic response tables. The budget precedes the
choice of the response Mask and its exact slices. -/
namespace LTF.RULES.RankTail.ResponsePrefixes
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k columns levels q key t u v : M}

theorem valuedPrefix (matching : ExtendibleTables.Prefix k u v) :
    Valued h k u key ↔ Valued h k v key := by
  constructor
  · rintro ⟨c,e,wf,typed,small,graph,yes⟩
    exact ⟨c,e,wf,typed,small,graph,(matching (pair c e) small).mp yes⟩
  · rintro ⟨c,e,wf,typed,small,graph,yes⟩
    exact ⟨c,e,wf,typed,small,graph,(matching (pair c e) small).mpr yes⟩

def Raises (h k columns q key t u : M) :=
  (∀ a b, lt a q → lt b columns → Coded.UniversalAt a b →
    (Valued h k t b ↔ Valued h k u b)) ∧
  (∀ b, lt b columns → Coded.UniversalAt q b →
    Valued h k t b → Valued h k u b) ∧
  Valued h k u key

theorem raisesDefined (h k columns q key t : M) :
    Definable (Raises h k columns q key t) := by
  unfold Definable Raises
  repeat' first
    | apply app₂ (valuedDefined h k)
    | apply app₂ Coded.universalAtDefined
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_iff
    | apply dp_imp
    | apply dp_all
    | apply dp_and

theorem raisesPrefix (matching : ExtendibleTables.Prefix k u v) :
    Raises h k columns q key t u ↔ Raises h k columns q key t v := by
  constructor
  · rintro ⟨earlier,keep,new⟩
    refine ⟨?_,?_,(valuedPrefix matching).mp new⟩
    · intro a b low bounded degree
      exact (earlier a b low bounded degree).trans (valuedPrefix matching)
    · intro b bounded degree old
      exact (valuedPrefix matching).mp (keep b bounded degree old)
  · rintro ⟨earlier,keep,new⟩
    refine ⟨?_,?_,(valuedPrefix matching).mpr new⟩
    · intro a b low bounded degree
      exact (earlier a b low bounded degree).trans (valuedPrefix matching).symm
    · intro b bounded degree old
      exact (valuedPrefix matching).mpr (keep b bounded degree old)

/-- This one bound applies to every later actual atomic response,
even when its Mask and strict slice codes have not yet been chosen. -/
theorem Best.blockRaise (best : Best h r seedP seedS k columns levels t)
    (lower : lt q levels) (small : lt key columns)
    (degree : Coded.UniversalAt q key) (old : ¬ Valued h k t key) :
    ∃ bound, ∀ cut, le bound cut → ∀ fresh,
      AtomicResponses.Family h r seedP seedS cut fresh →
      ¬ Raises h k columns q key t fresh := by
  apply ExtendibleTables.eventuallyExcluded
    (AtomicResponses.familyDefined h r seedP seedS)
    (AtomicResponses.familyClosed h r seedP seedS)
    (raisesDefined h k columns q key t)
    (fun _ _ matching => raisesPrefix matching)
  intro fresh bounded stable improved
  exact best.noRaise ⟨bounded,stable⟩ lower small degree
    improved.1 improved.2.1 old improved.2.2

#print axioms raisesDefined
#print axioms raisesPrefix
#print axioms Best.blockRaise
end LTF.RULES.RankTail.ResponsePrefixes
