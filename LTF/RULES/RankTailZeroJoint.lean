import LTF.RULES.RankTailTruncatedJoint
import LTF.RULES.RankTailJoint

/-! A real joint table when only positive sources are atomic.
Negative universal sources may have any internal degree. The uniform
reading sets all universal keys false and keeps both actual atomic
relations, so every raw instantiation, distribution and self rule is
satisfied without a joint-completion or liveness hypothesis. -/
namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s c e cut : M}

theorem zeroUniversal (i body e : M) :
    ¬ Truncate.Read (Terminal (num 0 : M)) (atom 4 i body) e := by
  obtain ⟨key,graph⟩ := Key.total e (atom 4 i body) (num 0)
  intro yes
  have atomic := zeroTerminal.mp ((readLeaf ⟨i,body,.inr (.inr rfl)⟩ graph).mp yes)
  exact atomicNotUniversal atomic (Truncate.universalKey graph)

/-- These are the actual raw families used by jointFromLow. -/
theorem zeroLaws (h boundary cut : M) :
    Truncate.LowAt (Terminal (num 0 : M)) h boundary cut := by
  intro c e admitted point
  refine ⟨?_,?_,?_⟩
  · intro x y a d degree small wf safe sub rank lower
    apply (Truncate.implication (terminalDefined (num 0)) (atom 4 x a) d e).mpr
    exact fun yes => (zeroUniversal x a e yes).elim
  · intro i a d degree wa wd absent small rank lower
    apply (Truncate.implication (terminalDefined (num 0))
      (atom 4 i (atom 3 a d)) (atom 3 a (atom 4 i d)) e).mpr
    exact fun yes => (zeroUniversal i (atom 3 a d) e yes).elim
  · intro i a degree wf small rank lower yes
    exact (zeroUniversal i a e yes).elim

theorem zeroPositive (source : Mask h b p s)
    (onlyAtomic : ∀ c e, mark p c e → AtomicPrefix.Atomic c)
    (positive : mark p c e) :
    Truncate.Read (Terminal (num 0 : M)) c e := by
  obtain ⟨i,j,equal | equal⟩ := onlyAtomic c e positive
  · subst c
    obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    exact (equality (num 0) left right).mpr
      ((((source _ e (.inl positive)).2.2.1 i j x y left right).1 rfl).1 positive)
  · subst c
    obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    exact (membership (num 0) left right).mpr
      ((((source _ e (.inl positive)).2.2.1 i j x y left right).2 rfl).1 positive)

theorem zeroNegative (source : Mask h b p s) (negative : mark s c e) :
    ¬ Truncate.Read (Terminal (num 0 : M)) c e := by
  obtain ⟨i,j,equal | equal | equal⟩ := source.leaf (.inr negative)
  · subst c
    obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    exact fun yes =>
      (((source _ e (.inr negative)).2.2.1 i j x y left right).1 rfl).2 negative
        ((equality (num 0) left right).mp yes)
  · subst c
    obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    exact fun yes =>
      (((source _ e (.inr negative)).2.2.1 i j x y left right).2 rfl).2 negative
        ((membership (num 0) left right).mp yes)
  · subst c
    exact zeroUniversal i j e

/-- One mask is enough. No restriction is placed on the degrees of
its negative universal assertions. All conclusions use the same table. -/
theorem zeroJoint (source : Mask h b p s)
    (onlyAtomic : ∀ c e, mark p c e → AtomicPrefix.Atomic c) (cut : M) :
    ∃ t, GlobalFiniteTable h p s cut t ∧ TableAtoms h cut t ∧
      ∀ i body e, lt (pair (atom 4 i body) e) cut →
        ¬ mark t (atom 4 i body) e := by
  let boundary := add p s
  have closed : RankPersistent.Closed boundary p s :=
    seedClosed (fun c e hit => source.formed hit)
  obtain ⟨t,table,matching,preserved⟩ :=
    Truncate.jointFromLow (terminalDefined (num 0)) (atomicAt (num 0))
      (zeroLaws h boundary cut) closed
      (fun c e _ _ => ⟨zeroPositive source onlyAtomic,zeroNegative source⟩)
  have atoms : TableAtoms h cut t := by
    intro i j e x y admitted left right
    constructor
    · intro small
      exact (matching (atom 0 i j) e small).trans
        ((Truncate.codedAtomic (num 0) boundary ⟨i,j,.inl rfl⟩).trans
          (equality (num 0) left right))
    · intro small
      exact (matching (atom 1 i j) e small).trans
        ((Truncate.codedAtomic (num 0) boundary ⟨i,j,.inr rfl⟩).trans
          (membership (num 0) left right))
  refine ⟨t,table,atoms,?_⟩
  intro i body e small yes
  obtain ⟨key,graph⟩ := Key.total e (atom 4 i body) (num 0)
  have after := (Truncate.readAt graph).trans
    (BooleanValue.truthLeaf (Truncate.terminalDefined (terminalDefined (num 0)) boundary)
      (Key.leaf graph ⟨i,body,.inr (.inr rfl)⟩))
  have original : Truncate.Read (Terminal (num 0 : M)) (atom 4 i body) e :=
    (readLeaf ⟨i,body,.inr (.inr rfl)⟩ graph).mpr
      ((after.mp ((matching _ _ small).mp yes)).1)
  exact zeroUniversal i body e original

#print axioms zeroLaws
#print axioms zeroPositive
#print axioms zeroNegative
#print axioms zeroJoint
end LTF.RULES.RankTail.Coded
