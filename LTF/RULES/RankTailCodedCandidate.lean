import LTF.RULES.RankTailAtomicReading
import LTF.RULES.RankTailWindowSeparation
import LTF.RULES.KeyPointBound

/-! A real finite candidate family. The universal bit code is bounded;
all window sources retain their actual signs. Its initial member is
constructed from the positive source keys, using the prepared finite
same-key separation theorem. -/
namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open Windows (Source)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s plan top key z bound c e r u v body : M}

def Candidate (h p s plan top bound z : M) :=
  lt z (pow (num 2) bound) ∧
    (∀ key, Source h p plan top key → Terminal z key) ∧
    (∀ key, Source h s plan top key → ¬ Terminal z key)

theorem candidateDefined (h p s plan top bound : M) :
    Definable (Candidate h p s plan top bound) := by
  unfold Definable Candidate
  apply dp_and (dp_lt (dt_var 0) (dt_const (pow (num 2) bound)))
  apply dp_and
  · apply dp_all
    exact dp_imp (app₁ (Windows.sourceDefined h p plan top) (dt_var 0))
      (app₂ terminalUniform (dt_var 1) (dt_var 0))
  · apply dp_all
    exact dp_imp (app₁ (Windows.sourceDefined h s plan top) (dt_var 0))
      (dp_not (app₂ terminalUniform (dt_var 1) (dt_var 0)))

theorem boundedCode {P : M → Prop} (predicate : Definable P) (bound : M)
    (below : ∀ key, P key → lt key bound) :
    ∃ z, lt z (pow (num 2) bound) ∧ ∀ key, bit z key ↔ P key := by
  obtain ⟨z,small,matching⟩ := comprehension predicate bound
  refine ⟨z,small,?_⟩
  intro key
  constructor
  · intro hit
    by_cases low : lt key bound
    · exact (matching key low).mp hit
    obtain ⟨q,_,a,_,equal⟩ := hit
    have high : le (pow (num 2) key) z := by
      rw [equal]
      exact le_trans (le_mul_of_pos_right _ (zero_lt_succ (mul (num 2) q)))
        (le_add_right (pair key q) a)
    exact (not_lt_of_le
      (le_trans (pow_le_pow_two (le_of_not_lt low)) high) small).elim
  · intro yes
    exact (matching key (below key yes)).mpr yes

theorem positiveAtomic (source : Mask h b p s)
    (origin : Source h p plan top key) (ordinary : ¬ Truncate.Universal key) :
    AtomicTruth key := by
  obtain ⟨c,e,q,window,hit,_,_,_,_,_,_,graph⟩ := origin
  obtain ⟨i,j,shape | shape | shape⟩ := source.leaf (.inl hit)
  · subst c
    obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    have yes := (((source _ e (.inl hit)).2.2.1 i j x y left right).1 rfl).1 hit
    have read := (equality (num 0) left right).mpr yes
    exact zeroTerminal.mp ((readLeaf (z := num 0) ⟨i,j,.inl rfl⟩ graph).mp read)
  · subst c
    obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    have yes := (((source _ e (.inl hit)).2.2.1 i j x y left right).2 rfl).1 hit
    have read := (membership (num 0) left right).mpr yes
    exact zeroTerminal.mp
      ((readLeaf (z := num 0) ⟨i,j,.inr (.inl rfl)⟩ graph).mp read)
  · subst c
    exact (ordinary (Truncate.universalKey graph)).elim

theorem negativeAtomic (source : Mask h b p s)
    (origin : Source h s plan top key) : ¬ AtomicTruth key := by
  obtain ⟨c,e,q,window,hit,_,_,_,_,_,_,graph⟩ := origin
  intro yes
  obtain ⟨i,j,shape | shape | shape⟩ := source.leaf (.inr hit)
  · subst c
    obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    have no := (((source _ e (.inr hit)).2.2.1 i j x y left right).1 rfl).2 hit
    have read := (readLeaf (z := num 0) ⟨i,j,.inl rfl⟩ graph).mpr
      (zeroTerminal.mpr yes)
    exact no ((equality (num 0) left right).mp read)
  · subst c
    obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    have no := (((source _ e (.inr hit)).2.2.1 i j x y left right).2 rfl).2 hit
    have read := (readLeaf (z := num 0) ⟨i,j,.inr (.inl rfl)⟩ graph).mpr
      (zeroTerminal.mpr yes)
    exact no ((membership (num 0) left right).mp read)
  · subst c
    exact atomicNotUniversal yes (Truncate.universalKey graph)

/-- The initial universal bits are exactly the positive window
source keys. The separation input refers to those actual keys. -/
theorem initial (source : Mask h b p s)
    (apart : ∀ key, Source h p plan top key → Source h s plan top key → False)
    (bounded : ∀ key, Source h p plan top key → lt key bound) :
    ∃ z, Candidate h p s plan top bound z := by
  have predicate : Definable (fun key : M =>
      Truncate.Universal key ∧ Source h p plan top key) := by
    unfold Definable
    exact dp_and (app₁ Truncate.universalDefined (dt_var 0))
      (app₁ (Windows.sourceDefined h p plan top) (dt_var 0))
  obtain ⟨z,small,reads⟩ := boundedCode predicate bound
    (fun key yes => bounded key yes.2)
  refine ⟨z,small,?_,?_⟩
  · intro key origin
    by_cases universal : Truncate.Universal key
    · exact .inr ⟨universal,(reads key).mpr ⟨universal,origin⟩⟩
    · exact .inl (positiveAtomic source origin universal)
  · intro key origin yes
    rcases yes with atomic | ⟨_,marked⟩
    · exact negativeAtomic source origin atomic
    · exact apart key ((reads key).mp marked).2 origin

theorem Candidate.sourcePositive (candidate : Candidate h p s plan top bound z)
    (leaf : Free.Leaf c) (graph : Key.Graph (num 0) e c key)
    (origin : Source h p plan top key) : Truncate.Read (Terminal z) c e :=
  (readLeaf leaf graph).mpr (candidate.2.1 key origin)

theorem Candidate.sourceNegative (candidate : Candidate h p s plan top bound z)
    (leaf : Free.Leaf c) (graph : Key.Graph (num 0) e c key)
    (origin : Source h s plan top key) : ¬ Truncate.Read (Terminal z) c e :=
  fun yes => candidate.2.2 key origin ((readLeaf leaf graph).mp yes)

theorem Candidate.sliceSigns (candidate : Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (inside : le r top) (admitted : Assignment.Admissible (names h) e)
    (covered : ∀ q, lt q r → ∀ window, Lookup plan q window →
      lt (pair body e) window) :
    ∀ c, lt c (S body) →
      (mark u c e → Truncate.Read (Terminal z) c e) ∧
      (mark v c e → ¬ Truncate.Read (Terminal z) c e) := by
  intro c small
  obtain ⟨key,graph⟩ := Key.total e c (num 0)
  constructor
  · intro yes
    exact candidate.sourcePositive (source.leaf (.inl (left.forget yes))) graph
      (Windows.sliceSource left inside yes admitted small covered graph)
  · intro no
    exact candidate.sourceNegative (source.leaf (.inr (right.forget no))) graph
      (Windows.sliceSource right inside no admitted small covered graph)

/-- The key bound and source challenge are selected before any
response mask. The only logical premise is the strict lower-rank IH. -/
theorem prepare {seed n start bottom : M}
    (lowerJoint : ∀ q, lt q top → Joint h q)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom) (requested : M) :
    ∃ bound b, le requested b ∧
      (∀ c e key, lt (pair c e) bottom →
        Key.Graph (num 0) e c key → lt key bound) ∧
      ∀ p s, Mask h b p s → RankPersistent.Closed top p s →
        ∃ z, Candidate h p s plan top bound z := by
  obtain ⟨bound,keys⟩ := Key.pointBound bottom
  obtain ⟨b,large,ready⟩ := Windows.prepareSeparation lowerJoint bottom requested
  refine ⟨bound,b,large,keys,?_⟩
  intro p s source closed
  have separated := ready p s source closed
  apply initial source
  · intro key positive negative
    exact separated.windowSources built within first positive negative
  · intro key origin
    obtain ⟨c,e,_,small,graph⟩ := Windows.bounded built within first origin
    exact keys c e key small graph

/-- Exact recoding of a proposed patch. Its atomic values, bounded
universal support, and both source-sign directions are the precise
obligations needed to remain in this concrete candidate family. -/
theorem recode {Q : M → Prop}
    (predicate : Definable Q)
    (ordinary : ∀ key, ¬ Truncate.Universal key → (Q key ↔ AtomicTruth key))
    (bounded : ∀ key, Truncate.Universal key → Q key → lt key bound)
    (positive : ∀ key, Source h p plan top key → Q key)
    (negative : ∀ key, Source h s plan top key → ¬ Q key) :
    ∃ z, Candidate h p s plan top bound z ∧
      ∀ key, Terminal z key ↔ Q key := by
  have allowed : Definable (fun key : M => Truncate.Universal key ∧ Q key) := by
    unfold Definable
    exact dp_and (app₁ Truncate.universalDefined (dt_var 0))
      (app₁ predicate (dt_var 0))
  obtain ⟨z,small,reads⟩ := boundedCode allowed bound
    (fun key yes => bounded key yes.1 yes.2)
  have matching (key : M) : Terminal z key ↔ Q key := by
    constructor
    · rintro (atomic | ⟨_,marked⟩)
      · exact (ordinary key (atomicNotUniversal atomic)).mpr atomic
      · exact ((reads key).mp marked).2
    · intro yes
      by_cases universal : Truncate.Universal key
      · exact .inr ⟨universal,(reads key).mpr ⟨universal,yes⟩⟩
      · exact .inl ((ordinary key universal).mp yes)
  refine ⟨z,⟨small,?_,?_⟩,matching⟩
  · exact fun key origin => (matching key).mpr (positive key origin)
  · exact fun key origin yes => negative key origin ((matching key).mp yes)

#print axioms candidateDefined
#print axioms initial
#print axioms Candidate.sliceSigns
#print axioms prepare
#print axioms recode
end LTF.RULES.RankTail.Coded
