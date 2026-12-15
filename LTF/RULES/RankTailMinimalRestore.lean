import LTF.RULES.RankTailMinimalTop
import LTF.RULES.RankTailNegativeFromPositive

/-! Restore a minimal actual response using a query bound computed
only from its original seed. Every auxiliary assertion already
belongs to the actual strict lower slices. A top negative source
is an original seed source and its real selector query is therefore
covered before any later response mask is chosen. -/
namespace LTF.RULES.RankTail.MinimalMask
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h b seedP seedS oldP oldS p s u v r c e degree cut table : M}

/-- An actual strict-slice table cannot lose any source of strictly
lower degree. This reads exactly the same pair table. -/
theorem Minimal.noLowerFailure
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (logical : GlobalFiniteTable h u v cut table)
    (typed : Assignment.Admissible (names h) e)
    (small : lt (pair c e) cut)
    (rank : Degree c degree) (lower : lt degree r)
    (lost : SourceFailure.Lost p s table c e) : False := by
  have member : RankSlice.Family r c :=
    ⟨minimal.mask.formed lost.marked,degree,rank,lower⟩
  have signs := logical.asserts typed small
  rcases lost with yes | no
  · exact yes.2 (signs.1 (left.keeps member yes.1))
  · exact signs.2 (right.keeps member no.1) no.2

/-- Only the original seed's selector queries need a precomputed
coverage bound. A failed auxiliary negative sign is already excluded
by the lower slice, without querying its later source code. -/
theorem Minimal.negativeInTable
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (largest : SeedRanks.Maximum seedP seedS r)
    (cover : SourceFailure.Covers seedP seedS cut)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (logical : GlobalFiniteTable h u v cut table)
    (atoms : Coded.TableAtoms h cut table)
    (typed : Assignment.Admissible (names h) e)
    (point : lt (pair c e) cut) (negative : mark s c e) :
    ¬ mark table c e := by
  intro yes
  have lost : SourceFailure.Lost p s table c e := .inr ⟨negative,yes⟩
  obtain ⟨i,body,equal⟩ := lost.universal minimal.mask atoms typed point
  subst c
  have original : mark seedS (atom 4 i body) e := by
    rcases ((minimal.reconstruct largest left right).2 _ _).mp negative with seed | low
    · exact seed
    · exact ((logical.asserts typed point).2 low yes).elim
  obtain ⟨parentDegree,parentRank⟩ := KeyDegree.total (atom 4 i body)
  have above := minimal.seedBound largest (.inr negative) parentRank
  obtain ⟨value,updated,j,a,childDegree,domain,selected,next,
      childRank,lower,childPoint,childLost,edge⟩ :=
    SourceFailure.negativeAt minimal.mask negative parentRank typed logical atoms point
      (fun value updated selected next =>
        cover.2 i body e original value updated selected next) yes
  exact minimal.noLowerFailure left right logical
    (Assignment.preserves typed domain next.1) childPoint childRank
    (lt_of_lt_of_le lower above) childLost

/-- Every missed positive source is a literal original seed
universal at the attained seed maximum. Atomic correctness and the
same strict slices discharge every other case. -/
theorem Minimal.positiveInTable
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (largest : SeedRanks.Maximum seedP seedS r)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (logical : GlobalFiniteTable h u v cut table)
    (atoms : Coded.TableAtoms h cut table)
    (top : ResponsePrefixes.TopPositive h r seedP cut table)
    (typed : Assignment.Admissible (names h) e)
    (point : lt (pair c e) cut) (positive : mark p c e) :
    mark table c e := by
  apply Classical.byContradiction
  intro no
  have lost : SourceFailure.Lost p s table c e := .inl ⟨positive,no⟩
  obtain ⟨i,body,equal⟩ := lost.universal minimal.mask atoms typed point
  subst c
  obtain ⟨degree,rank⟩ := KeyDegree.total (atom 4 i body)
  rcases minimal.seedBound largest (.inl positive) rank with lower | equal
  · exact minimal.noLowerFailure left right logical typed point rank lower lost
  · subst degree
    have original := (minimal.topPositive largest rank).mp positive
    exact no (top i body e original rank typed point)

/-- This is the actual full response mask on the same lower table.
Only original highest-degree positive seed bits remain to be supplied. -/
theorem Minimal.restoreTop
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (largest : SeedRanks.Maximum seedP seedS r)
    (cover : SourceFailure.Covers seedP seedS cut)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (logical : GlobalFiniteTable h u v cut table)
    (atoms : Coded.TableAtoms h cut table)
    (top : ResponsePrefixes.TopPositive h r seedP cut table) :
    GlobalFiniteTable h p s cut table := by
  apply logical.withSigns
  intro c e typed point
  exact ⟨minimal.positiveInTable largest left right logical atoms top typed point,
    minimal.negativeInTable largest cover left right logical atoms typed point⟩

/-- The original two seed codes determine the query bound before
any actual minimal Mask, strict slices, or table is supplied. -/
theorem prepareTop (seedP seedS : M) :
    ∃ bound, ∀ h b oldP oldS p s r u v cut table : M,
      le bound cut → Minimal h b seedP seedS oldP oldS p s →
      SeedRanks.Maximum seedP seedS r →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      GlobalFiniteTable h u v cut table → Coded.TableAtoms h cut table →
      ResponsePrefixes.TopPositive h r seedP cut table →
      GlobalFiniteTable h p s cut table := by
  obtain ⟨bound,cover⟩ := SourceFailure.covers seedP seedS
  refine ⟨bound,?_⟩
  intro h b oldP oldS p s r u v cut table large minimal largest left right logical atoms top
  exact minimal.restoreTop largest (cover.grow large) left right logical atoms top

#print axioms Minimal.noLowerFailure
#print axioms Minimal.negativeInTable
#print axioms Minimal.positiveInTable
#print axioms Minimal.restoreTop
#print axioms prepareTop
end LTF.RULES.RankTail.MinimalMask
