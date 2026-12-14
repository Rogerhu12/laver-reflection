import LTF.RULES.RankTailRefutationBound
import LTF.RULES.RankTailRefutationMaximum

/-! A false visible observation of the genuine prefix maximum
produces one fixed finite refutation problem on cofinal actual
responses. No certificate factory remains as a hypothesis. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
open ResponsePrefixes (Valued Visible)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k columns levels q chosen old : M}

theorem fixedProblem
    (best : ResponsePrefixes.Best h r seedP seedS k columns levels old)
    (lower : lt q levels) (small : lt chosen columns)
    (atDegree : Coded.UniversalAt q chosen)
    (denied : ¬ Valued h k old chosen)
    (visible : Visible h k chosen) :
    ∃ goalCut rows keyCut graph,
      KeyUniverse goalCut columns keyCut ∧
      FiniteCut.Catalogue goalCut rows ∧
      lt graph (graphBound goalCut rows columns q keyCut) ∧
      Cofinal h r seedP seedS k old rows goalCut columns q chosen keyCut graph := by
  have bigger : le r (add r (S q)) := le_add_right r (S q)
  have inside : lt q (add r (S q)) :=
    lt_of_lt_of_le (lt_succ_self q) (le_add_left r (S q))
  obtain ⟨bound,ready⟩ :=
    blockedGraph best lower small atDegree denied visible bigger inside
  obtain ⟨keyCut,keyScope,certificates⟩ := ready bound (le_refl bound)
  obtain ⟨rows,catalog⟩ := FiniteCut.catalogue bound
  obtain ⟨graph,bounded,actual⟩ := stabilizeCofinal best.atomicStable
    (fun later p s u v enough source keep left right =>
      certificates rows catalog later p s u v source enough keep left right)
  exact ⟨bound,rows,keyCut,graph,keyScope,catalog,bounded,actual⟩

#print axioms fixedProblem
end LTF.RULES.RankTail.FiniteRefutation
