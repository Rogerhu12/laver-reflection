import LTF.RULES.RankTailResponseNegative
import LTF.RULES.RankTailSeedMaximum
import LTF.RULES.RankTailAtomicPrefix

/-! What an extendible response prefix already decides about its
fixed seed. Every negative seed sign is respected. A positive seed
sign left false can only be a universal at the attained maximum
degree; no lower leaf or atomic leaf is an unresolved source. -/
namespace LTF.RULES.RankTail.ResponsePrefixes
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k t c e : M}

theorem belowPositive
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (marked : mark seedP c e) (member : RankSlice.Family r c)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair c e) k) : mark t c e := by
  obtain ⟨later,fresh,p,s,u,v,_,above,source,keep,left,right,table,matching,_⟩ :=
    continueAt stable k
  have actual : mark u c e := left.keeps member (keep.1 c e marked)
  have positive := (table.asserts admitted (lt_of_lt_of_le small above)).1 actual
  exact (matching (pair c e) small).mpr positive

/-- The maximum is taken over both original supports. Negative
universal rows at that boundary use their actual selector witness;
negative atoms are already strictly inside the slice. -/
theorem seedNegative
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (seed : Live h seedP seedS)
    (largest : SeedRanks.Maximum seedP seedS r)
    (large : le (num 16) r)
    (marked : mark seedS c e)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair c e) k) : ¬ mark t c e := by
  obtain ⟨i,a,equal | equal | equal⟩ := seed.leaf (.inr marked)
  · exact belowNegative stable marked
      ((AtomicPrefix.family ⟨i,a,.inl equal⟩).mono large) admitted small
  · exact belowNegative stable marked
      ((AtomicPrefix.family ⟨i,a,.inr equal⟩).mono large) admitted small
  · subst c
    obtain ⟨q,degree⟩ := KeyDegree.total (atom 4 i a)
    exact negativeUniversal stable marked degree
      (largest.member (.inr marked) degree) admitted small

theorem negativeSupport
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (seed : Live h seedP seedS)
    (largest : SeedRanks.Maximum seedP seedS r)
    (large : le (num 16) r) (room : le seedS k) :
    ∀ c e, Assignment.Admissible (names h) e →
      mark seedS c e → ¬ mark t c e := by
  intro c e admitted marked
  exact seedNegative stable seed largest large marked admitted
    (lt_of_lt_of_le (Names.bit_lt marked) room)

/-- This is a real source-row conclusion, rather than a negative
certificate inferred from the false table bit. -/
theorem missedPositive
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (seed : Live h seedP seedS)
    (largest : SeedRanks.Maximum seedP seedS r)
    (large : le (num 16) r)
    (marked : mark seedP c e)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair c e) k)
    (missing : ¬ mark t c e) :
    ∃ i a, c = atom 4 i a ∧ Degree c r := by
  obtain ⟨q,degree⟩ := KeyDegree.total c
  have same : q = r := by
    rcases largest.member (.inl marked) degree with lower | equal
    · exact (missing (belowPositive stable marked
        ⟨seed.formed (.inl marked),q,degree,lower⟩ admitted small)).elim
    · exact equal
  have atTop : Degree c r := same ▸ degree
  obtain ⟨i,a,equal | equal | equal⟩ := seed.leaf (.inl marked)
  · exact (missing (belowPositive stable marked
      ((AtomicPrefix.family ⟨i,a,.inl equal⟩).mono large) admitted small)).elim
  · exact (missing (belowPositive stable marked
      ((AtomicPrefix.family ⟨i,a,.inr equal⟩).mono large) admitted small)).elim
  · exact ⟨i,a,equal,atTop⟩

#print axioms belowPositive
#print axioms seedNegative
#print axioms negativeSupport
#print axioms missedPositive
end LTF.RULES.RankTail.ResponsePrefixes
