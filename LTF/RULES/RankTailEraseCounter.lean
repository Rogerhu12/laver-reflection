import LTF.RULES.RankTailEssential

/-! Deleting one signed source cannot produce a countertable unless
that same table reverses the deleted sign.  The proof restores the
original strict slice on that table, so the body and child conclusions
are simultaneous, not separately chosen witnesses. -/
namespace LTF.RULES.RankTail.MinimalMask
open LTF.A.Model LTF.H6
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {p s out c e degree body old a d k table h b i sourceEnv x z : M}
variable {P : Prop}

theorem Erase.restorePositive
    (erased : Erase p (pair c e) out)
    (before : RankSlice.Slice p degree old)
    (after : RankSlice.Slice out degree a)
    (actual : CheckedTables.Family a d e k table) (yes : bit table c) :
    CheckedTables.Family old d e k table := by
  refine ⟨⟨actual.1.1,?_⟩,actual.2⟩
  intro q small
  constructor
  · intro hit
    by_cases same : q = c
    · exact same.symm ▸ yes
    · apply (actual.1.2 q small).1
      apply after.keeps (before.member hit)
      apply erased.keeps ?_ (before.forget hit)
      exact fun equal => same (pair_inj equal).1
  · exact (actual.1.2 q small).2

theorem Erase.restoreNegative
    (erased : Erase s (pair c e) out)
    (before : RankSlice.Slice s degree old)
    (after : RankSlice.Slice out degree d)
    (actual : CheckedTables.Family a d e k table) (no : ¬ bit table c) :
    CheckedTables.Family a old e k table := by
  refine ⟨⟨actual.1.1,?_⟩,actual.2⟩
  intro q small
  constructor
  · exact (actual.1.2 q small).1
  · intro hit
    by_cases same : q = c
    · exact same.symm ▸ no
    · apply (actual.1.2 q small).2
      apply after.keeps (before.member hit)
      apply erased.keeps ?_ (before.forget hit)
      exact fun equal => same (pair_inj equal).1

theorem Erase.readPositive
    (erased : Erase p (pair c e) out)
    (forced : TailForces p s degree body e P)
    (left : RankSlice.Slice out degree a) (right : RankSlice.Slice s degree d)
    (actual : CheckedTables.Family a d e (S body) table) (yes : bit table c) :
    bit table body ↔ P := by
  obtain ⟨old,before⟩ := RankSlice.clip p degree
  exact (forced.onSlice before right) table
    (erased.restorePositive before left actual yes)

theorem Erase.readNegative
    (erased : Erase s (pair c e) out)
    (forced : TailForces p s degree body e P)
    (left : RankSlice.Slice p degree a) (right : RankSlice.Slice out degree d)
    (actual : CheckedTables.Family a d e (S body) table) (no : ¬ bit table c) :
    bit table body ↔ P := by
  obtain ⟨old,before⟩ := RankSlice.clip s degree
  exact (forced.onSlice left before) table
    (erased.restoreNegative before right actual no)

theorem Erase.positiveFlip
    (erased : Erase p (pair c e) out)
    (forced : TailForces p s degree body e P)
    (left : RankSlice.Slice out degree a) (right : RankSlice.Slice s degree d)
    (actual : CheckedTables.Family a d e (S body) table)
    (failed : ¬ (bit table body ↔ P)) : ¬ bit table c :=
  fun yes => failed (erased.readPositive forced left right actual yes)

theorem Erase.negativeFlip
    (erased : Erase s (pair c e) out)
    (forced : TailForces p s degree body e P)
    (left : RankSlice.Slice p degree a) (right : RankSlice.Slice out degree d)
    (actual : CheckedTables.Family a d e (S body) table)
    (failed : ¬ (bit table body ↔ P)) : bit table c := by
  apply Classical.byContradiction
  exact fun no => failed (erased.readNegative forced left right actual no)

/-- The body countervaluation and the reversed positive child bit are
witnessed by one actual checked table on the exact erased slices. -/
theorem BrokenBody.positiveCounter
    (erased : Erase p (pair c e) out)
    (broken : BrokenBody h b p s out s i body degree sourceEnv x z)
    (needed : Needed degree body z c e) :
    ∃ a d table, RankSlice.Slice out degree a ∧ RankSlice.Slice s degree d ∧
      CheckedTables.Family a d e (S body) table ∧ ¬ bit table c ∧
      ((mark out (atom 4 i body) sourceEnv ∧ ¬ bit table body) ∨
        (mark s (atom 4 i body) sourceEnv ∧ bit table body)) := by
  have same : z = e := needed.1
  subst z
  rcases broken.2.2 with positive | negative
  · obtain ⟨a,d,table,left,right,actual,bad⟩ := countertable positive.2.2.2.2
    have childFalse := erased.positiveFlip positive.2.2.2.1 left right actual bad
    have bodyFalse : ¬ bit table body :=
      fun yes => bad ⟨fun _ => True.intro,fun _ => yes⟩
    exact ⟨a,d,table,left,right,actual,childFalse,.inl ⟨positive.1,bodyFalse⟩⟩
  · obtain ⟨a,d,table,left,right,actual,bad⟩ := countertable negative.2.2.2.2
    have childFalse := erased.positiveFlip negative.2.2.2.1 left right actual bad
    have bodyTrue : bit table body := by
      apply Classical.byContradiction
      exact fun no => bad ⟨no,False.elim⟩
    exact ⟨a,d,table,left,right,actual,childFalse,.inr ⟨negative.1,bodyTrue⟩⟩

theorem BrokenBody.negativeCounter
    (erased : Erase s (pair c e) out)
    (broken : BrokenBody h b p s p out i body degree sourceEnv x z)
    (needed : Needed degree body z c e) :
    ∃ a d table, RankSlice.Slice p degree a ∧ RankSlice.Slice out degree d ∧
      CheckedTables.Family a d e (S body) table ∧ bit table c ∧
      ((mark p (atom 4 i body) sourceEnv ∧ ¬ bit table body) ∨
        (mark out (atom 4 i body) sourceEnv ∧ bit table body)) := by
  have same : z = e := needed.1
  subst z
  rcases broken.2.2 with positive | negative
  · obtain ⟨a,d,table,left,right,actual,bad⟩ := countertable positive.2.2.2.2
    have childTrue := erased.negativeFlip positive.2.2.2.1 left right actual bad
    have bodyFalse : ¬ bit table body :=
      fun yes => bad ⟨fun _ => True.intro,fun _ => yes⟩
    exact ⟨a,d,table,left,right,actual,childTrue,.inl ⟨positive.1,bodyFalse⟩⟩
  · obtain ⟨a,d,table,left,right,actual,bad⟩ := countertable negative.2.2.2.2
    have childTrue := erased.negativeFlip negative.2.2.2.1 left right actual bad
    have bodyTrue : bit table body := by
      apply Classical.byContradiction
      exact fun no => bad ⟨no,False.elim⟩
    exact ⟨a,d,table,left,right,actual,childTrue,.inr ⟨negative.1,bodyTrue⟩⟩

#print axioms Erase.restorePositive
#print axioms Erase.restoreNegative
#print axioms Erase.positiveFlip
#print axioms Erase.negativeFlip
#print axioms BrokenBody.positiveCounter
#print axioms BrokenBody.negativeCounter
end LTF.RULES.RankTail.MinimalMask
