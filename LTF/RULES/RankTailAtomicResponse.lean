import LTF.RULES.RankTailActualTruth

/-! Atomic response tests inside one fixed actual family.
The reverse implications use its genuine extendible history.
No response is promoted from a subfamily to a larger family. -/
namespace LTF.RULES.RankTail.RelativeResponses
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h r seedP seedS historyCut current i x y u v e : M}

/-- A formula whose actual tables have a fixed value responds
eventually exactly when that value holds. -/
private theorem eventualAt {c : M} {P : Prop}
    (stable : ExtendibleTables.Extendible F historyCut current)
    (reads : ∀ cut table, F cut table → lt (pair c e) cut →
      (mark table c e ↔ P)) :
    EventuallyTrue F historyCut current c e ↔ P := by
  constructor
  · rintro ⟨bound,ready⟩
    let cut := add historyCut (add bound (S (pair c e)))
    have room : le historyCut cut := le_add_right _ _
    obtain ⟨table,good,matching⟩ := stable cut room
    have rest : le (add bound (S (pair c e))) cut :=
      le_add_left _ _
    have large : le bound cut := le_trans (le_add_right _ _) rest
    have point : lt (pair c e) cut :=
      lt_of_lt_of_le (lt_succ_self _) (le_trans (le_add_left _ _) rest)
    exact (reads cut table good point).mp
      (ready cut table large good matching)
  · intro yes
    exact ⟨S (pair c e),fun cut table large good _ =>
      (reads cut table good (lt_of_lt_of_le (lt_succ_self _) large)).mpr yes⟩

theorem EventuallyTrue.equalityIff
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (stable : ExtendibleTables.Extendible F historyCut current)
    (typed : Assignment.Admissible (names h) e)
    (left : Lookup e x u) (right : Lookup e y v) :
    EventuallyTrue F historyCut current (atom 0 x y) e ↔ u = v := by
  apply eventualAt stable
  intro cut table good small
  exact (((actual cut table good).2.tableAtoms x y e u v typed left right).1 small)

theorem EventuallyTrue.membershipIff
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (stable : ExtendibleTables.Extendible F historyCut current)
    (typed : Assignment.Admissible (names h) e)
    (left : Lookup e x u) (right : Lookup e y v) :
    EventuallyTrue F historyCut current (atom 1 x y) e ↔ Names.mem u v := by
  apply eventualAt stable
  intro cut table good small
  exact (((actual cut table good).2.tableAtoms x y e u v typed left right).2 small)

/-- The binder is absent from both actual atomic coordinates.
Its responses depend precisely on their current values. -/
theorem Responds.equalityIff
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (stable : ExtendibleTables.Extendible F historyCut current)
    (typed : Assignment.Admissible (names h) e)
    (leftName : x ≠ i) (rightName : y ≠ i)
    (left : Lookup e x u) (right : Lookup e y v) :
    Responds F h historyCut current i (atom 0 x y) e ↔ u = v := by
  constructor
  · intro response
    obtain ⟨value,lookup⟩ := Diagonal.existsLookup e i
    have domain := typed i value lookup
    obtain ⟨updated,next⟩ := Choice.nextExists e i value
    exact (EventuallyTrue.equalityIff actual stable
      (Assignment.preserves typed domain next.1)
      (next.1.2 x leftName u left) (next.1.2 y rightName v right)).mp
      (response value updated domain next)
  · intro yes value updated domain next
    exact (EventuallyTrue.equalityIff actual stable
      (Assignment.preserves typed domain next.1)
      (next.1.2 x leftName u left) (next.1.2 y rightName v right)).mpr yes

theorem Responds.membershipIff
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (stable : ExtendibleTables.Extendible F historyCut current)
    (typed : Assignment.Admissible (names h) e)
    (leftName : x ≠ i) (rightName : y ≠ i)
    (left : Lookup e x u) (right : Lookup e y v) :
    Responds F h historyCut current i (atom 1 x y) e ↔ Names.mem u v := by
  constructor
  · intro response
    obtain ⟨value,lookup⟩ := Diagonal.existsLookup e i
    have domain := typed i value lookup
    obtain ⟨updated,next⟩ := Choice.nextExists e i value
    exact (EventuallyTrue.membershipIff actual stable
      (Assignment.preserves typed domain next.1)
      (next.1.2 x leftName u left) (next.1.2 y rightName v right)).mp
      (response value updated domain next)
  · intro yes value updated domain next
    exact (EventuallyTrue.membershipIff actual stable
      (Assignment.preserves typed domain next.1)
      (next.1.2 x leftName u left) (next.1.2 y rightName v right)).mpr yes

#print axioms EventuallyTrue.equalityIff
#print axioms EventuallyTrue.membershipIff
#print axioms Responds.equalityIff
#print axioms Responds.membershipIff
end LTF.RULES.RankTail.RelativeResponses
