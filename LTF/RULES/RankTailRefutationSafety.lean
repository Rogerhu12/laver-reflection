import LTF.RULES.RankTailRefutationSources
import LTF.RULES.RankTailAuxiliaryExclusion

/-! Bounded safety of the actual response removes the negative-key
premise for the fixed source code extracted from its failure graph.
The whole key class is excluded using the graph's universal shape. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
open Diagonal (atom)
open ResponsePrefixes (NoNegativeBelow)
variable {M : Type} [Ops M] [IsPA M]
variable {h u v s r a d rows cut k columns q chosen old keyCut graph : M}

/-- Only the actual negative slice is needed: the certificate gives
its point bound and admitted assignment, and the slice returns that
literal mark to the same response's negative support. -/
theorem Certificate.safeNegative
    (certificate : Certificate h u v rows cut k columns q chosen old keyCut graph)
    (sources : Sources graph a d)
    (right : RankSlice.Slice s r v)
    (safe : NoNegativeBelow h cut s chosen)
    (universal : Truncate.Universal chosen) :
    ∀ c e, mark d c e → ¬ Key.Graph (num 0) e c chosen := by
  intro c e marked origin
  have used := certificate.usedNegative ((sources.2 c e).mp marked)
  obtain ⟨i,bodyKey,shape⟩ := universal
  have shaped : Key.Graph (num 0) e c
      (atom 4 (Key.boundKey i) bodyKey) := shape ▸ origin
  obtain ⟨body,scope,code,_,_⟩ := shaped.outputAll
  subst c
  exact safe i body e used.1 used.2.1 origin (right.forget used.2.2)

#print axioms Certificate.safeNegative
end LTF.RULES.RankTail.FiniteRefutation
