import LTF.RULES.RankTailMinimalReach
import LTF.RULES.RankTailEssential
import LTF.RULES.RankTailResponseComplete

/-! Every genuinely new signed assertion of a minimal response has
strictly smaller degree than the original seed maximum. In particular
the full actual mask is exactly its original seed together with its
strict lower slices. The statement concerns the same mask, not a
replacement response or a bound on unrelated future masks. -/
namespace LTF.RULES.RankTail.MinimalMask
open LTF.A.Model LTF.H6
open Diagonal (atom)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h b seedP seedS oldP oldS p s c e degree bound u v : M}

theorem Minimal.positiveBelow
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (largest : SeedRanks.Maximum seedP seedS bound)
    (hit : mark p c e) (new : ¬ mark seedP c e)
    (rank : Degree c degree) : lt degree bound := by
  obtain ⟨out,i,body,parentDegree,env,value,z,erased,broken,needed⟩ :=
    minimal.positiveParent hit new
  have included : Free.Includes out s p s :=
    ⟨fun a f marked => erased.forget _ marked,fun _ _ marked => marked⟩
  have marked : mark p (atom 4 i body) env ∨ mark s (atom 4 i body) env :=
    broken.2.2.elim (fun yes => .inl (included.1 _ _ yes.1))
      (fun no => .inr (included.2 _ _ no.1))
  have upper := minimal.universalDegree largest marked broken.1
  obtain ⟨formed,actual,actualRank,lower⟩ := needed.2.2
  have same : degree = actual := KeyDegree.unique rank actualRank
  exact same.symm ▸ lt_of_lt_of_le lower upper

theorem Minimal.negativeBelow
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (largest : SeedRanks.Maximum seedP seedS bound)
    (hit : mark s c e) (new : ¬ mark seedS c e)
    (rank : Degree c degree) : lt degree bound := by
  obtain ⟨out,i,body,parentDegree,env,value,z,erased,broken,needed⟩ :=
    minimal.negativeParent hit new
  have included : Free.Includes p out p s :=
    ⟨fun _ _ marked => marked,fun a f marked => erased.forget _ marked⟩
  have marked : mark p (atom 4 i body) env ∨ mark s (atom 4 i body) env :=
    broken.2.2.elim (fun yes => .inl (included.1 _ _ yes.1))
      (fun no => .inr (included.2 _ _ no.1))
  have upper := minimal.universalDegree largest marked broken.1
  obtain ⟨formed,actual,actualRank,lower⟩ := needed.2.2
  have same : degree = actual := KeyDegree.unique rank actualRank
  exact same.symm ▸ lt_of_lt_of_le lower upper

theorem Minimal.seedBound
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (largest : SeedRanks.Maximum seedP seedS bound)
    (hit : mark p c e ∨ mark s c e) (rank : Degree c degree) :
    le degree bound := by
  rcases hit with yes | no
  · by_cases root : mark seedP c e
    · exact largest.member (.inl root) rank
    · exact .inl (minimal.positiveBelow largest yes root rank)
  · by_cases root : mark seedS c e
    · exact largest.member (.inr root) rank
    · exact .inl (minimal.negativeBelow largest no root rank)

theorem Minimal.seedMaximum
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (largest : SeedRanks.Maximum seedP seedS bound) :
    SeedRanks.Maximum p s bound := by
  constructor
  · obtain ⟨a,f,marked,rank⟩ := largest.1
    exact ⟨a,f,marked.imp (minimal.seed.1 a f) (minimal.seed.2 a f),rank⟩
  · rintro degree ⟨a,f,marked,rank⟩
    exact minimal.seedBound largest marked rank

theorem Minimal.closedAtSeed
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (largest : SeedRanks.Maximum seedP seedS bound) :
    RankPersistent.Closed (S bound) p s :=
  (minimal.seedMaximum largest).closed (fun a f marked => minimal.mask.formed marked)

theorem Minimal.topPositive
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (largest : SeedRanks.Maximum seedP seedS bound)
    (rank : Degree c bound) : mark p c e ↔ mark seedP c e := by
  constructor
  · intro hit
    apply Classical.byContradiction
    intro absent
    exact lt_irrefl bound (minimal.positiveBelow largest hit absent rank)
  · exact minimal.seed.1 c e

theorem Minimal.topNegative
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (largest : SeedRanks.Maximum seedP seedS bound)
    (rank : Degree c bound) : mark s c e ↔ mark seedS c e := by
  constructor
  · intro hit
    apply Classical.byContradiction
    intro absent
    exact lt_irrefl bound (minimal.negativeBelow largest hit absent rank)
  · exact minimal.seed.2 c e

/-- No maximal-degree auxiliary assertion remains. All non-root
assertions already lie in the same actual strict lower slices. -/
theorem Minimal.reconstruct
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (largest : SeedRanks.Maximum seedP seedS bound)
    (left : RankSlice.Slice p bound u)
    (right : RankSlice.Slice s bound v) :
    (∀ c e, mark p c e ↔ mark seedP c e ∨ mark u c e) ∧
    (∀ c e, mark s c e ↔ mark seedS c e ∨ mark v c e) := by
  constructor
  · intro c e
    constructor
    · intro hit
      by_cases root : mark seedP c e
      · exact .inl root
      · obtain ⟨degree,rank⟩ := KeyDegree.total c
        exact .inr (left.keeps
          ⟨minimal.mask.formed (.inl hit),degree,rank,
            minimal.positiveBelow largest hit root rank⟩ hit)
    · exact fun hit => hit.elim (minimal.seed.1 c e) left.forget
  · intro c e
    constructor
    · intro hit
      by_cases root : mark seedS c e
      · exact .inl root
      · obtain ⟨degree,rank⟩ := KeyDegree.total c
        exact .inr (right.keeps
          ⟨minimal.mask.formed (.inr hit),degree,rank,
            minimal.negativeBelow largest hit root rank⟩ hit)
    · exact fun hit => hit.elim (minimal.seed.2 c e) right.forget


/-- Completing the original seed on the very same lower table is
exactly enough to restore every assertion of this minimal response. -/
theorem Minimal.restoreFromSeed {cut table : M}
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (largest : SeedRanks.Maximum seedP seedS bound)
    (left : RankSlice.Slice p bound u)
    (right : RankSlice.Slice s bound v)
    (actual : GlobalFiniteTable h u v cut table)
    (seedSigns : ∀ c e, Assignment.Admissible (Tower.names h) e →
      lt (pair c e) cut →
      (mark seedP c e → mark table c e) ∧
      (mark seedS c e → ¬ mark table c e)) :
    GlobalFiniteTable h p s cut table := by
  have partition := minimal.reconstruct largest left right
  apply actual.withSigns
  intro c e typed small
  have lower := actual.asserts typed small
  have roots := seedSigns c e typed small
  exact ⟨fun hit => ((partition.1 c e).mp hit).elim roots.1 lower.1,
    fun hit => ((partition.2 c e).mp hit).elim roots.2 lower.2⟩

#print axioms Minimal.restoreFromSeed
#print axioms Minimal.positiveBelow
#print axioms Minimal.negativeBelow
#print axioms Minimal.seedMaximum
#print axioms Minimal.closedAtSeed
#print axioms Minimal.topPositive
#print axioms Minimal.topNegative
#print axioms Minimal.reconstruct
end LTF.RULES.RankTail.MinimalMask
