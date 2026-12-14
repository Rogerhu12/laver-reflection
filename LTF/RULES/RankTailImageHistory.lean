import LTF.RULES.RankTailImageFamily

/-! Preserve every bit of a finite image history while recording
new transformed WF/admitted queries. Untyped bits are carried as
history bits, rather than assigned a spurious semantic reading. -/
namespace LTF.RULES.RankTail.EvaluationImage
open LTF.A.Model LTF.H6
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop} {Eval : M → M → M → Prop}
variable {h z k old cut original : M}

theorem encodeAfter (defined : Definable₃ Eval)
    (room : le k cut) (history : Exact h Eval z k old) :
    ∃ table, lt table (pow (num 2) cut) ∧
      Exact h Eval z cut table ∧ ExtendibleTables.Prefix k old table := by
  let P := fun index : M =>
    (lt index k ∧ bit old index) ∨
      (¬ lt index k ∧ lt index cut ∧
        ∃ c e, index = pair c e ∧ WF c ∧
          Assignment.Admissible (names h) e ∧ Eval z c e)
  have dp : Definable P := by
    unfold Definable P
    repeat' first
      | apply app₃ defined
      | apply app₁ NormImages.wfDefined
      | apply SelfInner.admittedDef
      | apply dp_bit
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_lt
      | apply dp_not
      | apply dp_and
      | apply dp_or
      | apply dp_ex
  obtain ⟨table,small,records⟩ := Coded.boundedCode dp cut (by
    intro index hit
    rcases hit with before | after
    · exact lt_of_lt_of_le before.1 room
    · exact after.2.1)
  have matching : ExtendibleTables.Prefix k old table := by
    intro index low
    constructor
    · intro bitOld
      exact (records index).mpr (.inl ⟨low,bitOld⟩)
    · intro hit
      rcases (records index).mp hit with before | after
      · exact before.2
      · exact (after.1 low).elim
  refine ⟨table,small,?_,matching⟩
  intro c e wf typed point
  by_cases before : lt (pair c e) k
  · exact (history c e wf typed before).trans (matching (pair c e) before)
  · constructor
    · intro yes
      exact (records (pair c e)).mpr
        (.inr ⟨before,point,c,e,rfl,wf,typed,yes⟩)
    · intro hit
      rcases (records (pair c e)).mp hit with previous | after
      · exact (before previous.1).elim
      · obtain ⟨_,_,d,f,equal,_,_,yes⟩ := after
        obtain ⟨rfl,rfl⟩ := pair_inj equal
        exact yes

/-- Construct a genuine member of the image family with the whole
old image prefix unchanged. Its original witness is the given
actual old-family member, not a separately chosen table. -/
theorem familyAfter (defined : Definable₃ Eval)
    (source : F cut original)
    (reading : Exact h (fun z c e => Truncate.Read (Coded.Terminal z) c e)
      z cut original)
    (room : le k cut) (history : Exact h Eval z k old) :
    ∃ table, Family h F Eval cut table ∧
      ExtendibleTables.Prefix k old table := by
  obtain ⟨table,_,after,matching⟩ := encodeAfter defined room history
  exact ⟨table,⟨original,z,source,reading,after⟩,matching⟩

#print axioms encodeAfter
#print axioms familyAfter
end LTF.RULES.RankTail.EvaluationImage
