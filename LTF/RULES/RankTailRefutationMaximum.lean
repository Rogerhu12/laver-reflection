import LTF.RULES.RankTailRefutationPersistent
import LTF.RULES.RankTailSeedRestriction

/-! Freeze the failure graph while keeping the exact old maximum. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old rows goalCut columns levels q chosen keyCut graph : M}

theorem Cofinal.freezeBest
    (cofinal : Cofinal h r seedP seedS k old rows goalCut columns q chosen keyCut graph)
    (best : ResponsePrefixes.Best h r seedP seedS k columns levels old) :
    ∃ a d positive negative,
      lt a (pow (num 2) goalCut) ∧ lt d (pow (num 2) goalCut) ∧
      Sources graph a d ∧ RankedLive h r a d ∧
      Certificate h a d rows goalCut k columns q chosen old keyCut graph ∧
      (∀ c e, mark positive c e ↔ mark seedP c e ∨ mark a c e) ∧
      (∀ c e, mark negative c e ↔ mark seedS c e ∨ mark d c e) ∧
      Free.Includes seedP seedS positive negative ∧
      Cofinal h r positive negative k old rows goalCut columns q chosen keyCut graph ∧
      Live h positive negative ∧
      ResponsePrefixes.Best h r positive negative k columns levels old := by
  obtain ⟨a,d,positive,negative,smallA,smallD,sources,ranked,certificate,
    left,right,actual,live,stable⟩ := cofinal.freeze
  have keep : Free.Includes seedP seedS positive negative :=
    ⟨fun c e hit => (left c e).mpr (.inl hit),
      fun c e hit => (right c e).mpr (.inl hit)⟩
  exact ⟨a,d,positive,negative,smallA,smallD,sources,ranked,certificate,
    left,right,keep,actual,live,best.strengthenSeed keep stable⟩

#print axioms Cofinal.freezeBest
end LTF.RULES.RankTail.FiniteRefutation
