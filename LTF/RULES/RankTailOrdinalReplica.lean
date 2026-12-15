import LTF.RULES.RankTailBoundedNames

/-! Small actual replicas for ordinal bottom names, completing the
one-name atomic diagram construction at height zero. -/
namespace LTF.RULES.RankTail.BoundedNames
open LTF.A.Model LTF.H6
open Names (domain mem ord)
open Tower (cap lim)
variable {M : Type} [Ops M] [IsPA M]
variable {bound x i k : M}

private theorem ordinalCap (column : lt i (num 2))
    (level : lt k (S (S bound))) : lt (ord i k) (cap bound) := by
  have atMostOne : le i (num 1) := by
    apply lt_succ.mp
    simpa only [numeral 1] using column
  have atLeastOne : le (num 1 : M) (pow (num 2) bound) := by
    rw [numeral 0]
    exact succ_le_of_lt (two_pow_pos _)
  have left := mul_le_mul_left (le_trans atMostOne atLeastOne) (num 2)
  exact pair_lt_pair (lt_of_le_of_lt left (lt_succ_self _)) level

private theorem beforeRight {j l old fresh : M}
    (small : lt l bound) (oldLarge : le bound old) (newLarge : le bound fresh) :
    Names.before j l i old ↔ Names.before j l i fresh := by
  constructor
  · rintro (lower | ⟨same,_⟩)
    · exact .inl lower
    · exact .inr ⟨same,lt_of_lt_of_le small newLarge⟩
  · rintro (lower | ⟨same,_⟩)
    · exact .inl lower
    · exact .inr ⟨same,lt_of_lt_of_le small oldLarge⟩

private theorem beforeLeft {j l old fresh : M}
    (small : lt l bound) (oldLarge : le bound old) (newLarge : le bound fresh) :
    Names.before i old j l ↔ Names.before i fresh j l := by
  constructor
  · rintro (lower | ⟨_,contrary⟩)
    · exact .inl lower
    · exact (lt_asymm (lt_of_lt_of_le small oldLarge) contrary).elim
  · rintro (lower | ⟨_,contrary⟩)
    · exact .inl lower
    · exact (lt_asymm (lt_of_lt_of_le small newLarge) contrary).elim

theorem ordinalDiagram (typed : domain (ord i k) (num 0))
    (large : le (lim bound) (ord i k)) :
    ∃ name, domain name (num 0) ∧ lt bound name ∧ lt name (lim bound) ∧
      ¬ mem (ord i k) (ord i k) ∧ ¬ mem name name ∧
      ∀ old, lt old bound → domain old (num 0) →
        (mem old name ↔ mem old (ord i k)) ∧
        (mem name old ↔ mem (ord i k) old) ∧
        name ≠ old ∧ ord i k ≠ old := by
  have column : lt i (num 2) := by
    simpa only [numeral 1,numeral 0] using (Names.ord_iff.mp typed)
  have oldLevel : le bound k := by
    apply le_of_not_lt
    intro short
    have low := ordinalCap column
      (lt_trans short (lt_trans (lt_succ_self _) (lt_succ_self _)))
    exact not_lt_of_le large (lt_trans low (Tower.lt_cap (cap bound)))
  let name := ord i (S bound)
  have domainName : domain name (num 0) := by
    apply Names.ord_dom
    simpa only [numeral 1,numeral 0] using column
  have newLarge : lt bound name :=
    lt_trans (lt_succ_self _) (snd_lt_pair _ _)
  have oldLarge : lt bound (ord i k) :=
    lt_of_lt_of_le (Tower.lt_lim bound) large
  have smallName : lt name (lim bound) :=
    lt_trans (ordinalCap column (lt_succ_self _)) (Tower.lt_cap (cap bound))
  have newLevel : le bound (S bound) := .inl (lt_succ_self _)
  refine ⟨name,domainName,newLarge,smallName,
    Names.irrefl_ord _ _,Names.irrefl_ord _ _,?_⟩
  intro old smallOld typedOld
  have notNew : name ≠ old := by
    intro equal
    have strict := lt_trans smallOld newLarge
    rw [equal] at strict
    exact lt_irrefl old strict
  have notOld : ord i k ≠ old := by
    intro equal
    have strict := lt_trans smallOld oldLarge
    rw [equal] at strict
    exact lt_irrefl old strict
  refine ⟨?_,?_,notNew,notOld⟩
  · rcases Names.inspect typedOld with
      ⟨j,l,rfl,_⟩ | ⟨_,_,impossible⟩ | ⟨bits,rfl,_,_⟩ | ⟨_,_,impossible⟩
    · have smallLevel : lt l bound := lt_trans (snd_lt_pair _ _) smallOld
      exact Names.comparable.trans
        ((beforeRight smallLevel newLevel oldLevel).trans Names.comparable.symm)
    · exact (not_lt_zero _ impossible).elim
    · have noMember (level : M) : ¬ mem (Names.bag bits) (ord i level) := by
        intro member
        obtain ⟨j,l,same,_⟩ := Names.mem_ord.mp member
        exact Names.bag_ne_ord same
      exact iff_of_false (noMember (S bound)) (noMember k)
    · exact (not_lt_zero _ impossible).elim
  · rcases Names.inspect typedOld with
      ⟨j,l,rfl,_⟩ | ⟨_,_,impossible⟩ | ⟨bits,rfl,_,_⟩ | ⟨_,_,impossible⟩
    · have smallLevel : lt l bound := lt_trans (snd_lt_pair _ _) smallOld
      exact Names.comparable.trans
        ((beforeLeft smallLevel newLevel oldLevel).trans Names.comparable.symm)
    · exact (not_lt_zero _ impossible).elim
    · have finite : FiniteGraph.FiniteName (Names.bag bits) := .inr ⟨bits,rfl⟩
      have noNew : ¬ mem name (Names.bag bits) := fun member =>
        lt_asymm (lt_trans smallOld newLarge)
          (Separator.member_lt typedOld finite member)
      have noOld : ¬ mem (ord i k) (Names.bag bits) := fun member =>
        lt_asymm (lt_trans smallOld oldLarge)
          (Separator.member_lt typedOld finite member)
      exact iff_of_false noNew noOld
    · exact (not_lt_zero _ impossible).elim

/-- Every admitted bottom value outside the numeric selector has a
genuine small value with the same atomic diagram over all old names
below the parameter bound. This includes membership in both
directions, equality and self-membership. -/
theorem smallDiagram (typed : domain x (num 0))
    (large : le (lim bound) x) :
    ∃ name, domain name (num 0) ∧ lt bound name ∧ lt name (lim bound) ∧
      ¬ mem x x ∧ ¬ mem name name ∧
      ∀ old, lt old bound → domain old (num 0) →
        (mem old name ↔ mem old x) ∧ (mem name old ↔ mem x old) ∧
        name ≠ old ∧ x ≠ old := by
  by_cases ordinal : ∃ i k, x = ord i k
  · obtain ⟨i,k,rfl⟩ := ordinal
    exact ordinalDiagram typed large
  · have nonordinal : Chains.NonOrd x :=
      fun i k equal => ordinal ⟨i,k,equal⟩
    obtain ⟨name,admitted,_,newLarge,small,oldSelf,newSelf,diagram⟩ :=
      nonordinalDiagram typed nonordinal (lt_of_lt_of_le (Tower.lt_lim bound) large)
    exact ⟨name,admitted,newLarge,small,oldSelf,newSelf,diagram⟩

#print axioms ordinalDiagram
#print axioms smallDiagram
end LTF.RULES.RankTail.BoundedNames
