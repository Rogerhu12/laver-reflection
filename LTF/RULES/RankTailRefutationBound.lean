import LTF.RULES.RankTailRefutationCompletion
import LTF.RULES.RankTailRefutationGraph

/-! Fix the finite assignment universe before choosing the response
Mask. Every value-key of every catalogue formula is inside this
universe, as are all priority columns. The resulting actual refutation
graph has a bound independent of the source-mask codes. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
open ResponsePrefixes (Valued Visible)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k columns levels q chosen old boundary : M}

def KeyUniverse (cut columns keyCut : M) :=
  le columns keyCut ∧ ∀ c e key, lt c cut → lt e cut →
    Key.Graph (num 0) e c key → lt key keyCut

theorem keyUniverse (cut columns : M) :
    ∃ keyCut, KeyUniverse cut columns keyCut := by
  obtain ⟨bound,keys⟩ := Key.pointBound (pair cut cut)
  refine ⟨add columns bound,le_add_right columns bound,?_⟩
  intro c e key first second graph
  exact lt_of_lt_of_le (keys c e key (pair_lt_pair first second) graph)
    (le_add_left columns bound)

theorem KeyUniverse.catalogue {cut rows keyCut c e key : M}
    (universe : KeyUniverse cut columns keyCut)
    (catalog : FiniteCut.Catalogue cut rows)
    {head tail : M} (row : FiniteCut.At rows head tail e)
    (position : c = head ∨ c = tail)
    (graph : Key.Graph (num 0) e c key) : lt key keyCut := by
  obtain ⟨first,second,env,_⟩ := (catalog head tail e).mp row
  exact universe.2 c e key
    (position.elim (fun equal => equal.symm ▸ first)
      (fun equal => equal.symm ▸ second)) env graph

/-- All arbitrary finite assignments over the actual catalogue keys
are covered. The catalogue and key universe precede the later source,
and the sole subsequent graph bound omits p, s, u and v. -/
theorem blockedGraph
    (best : ResponsePrefixes.Best h r seedP seedS k columns levels old)
    (lower : lt q levels) (small : lt chosen columns)
    (atDegree : Coded.UniversalAt q chosen)
    (denied : ¬ Valued h k old chosen)
    (visible : Visible h k chosen)
    (bigger : le r boundary) (below : lt q boundary) :
    ∃ bound, ∀ cut, le bound cut →
      ∃ keyCut, KeyUniverse cut columns keyCut ∧
      ∀ rows, FiniteCut.Catalogue cut rows →
      ∀ actualChallenge p s u v,
        Mask h actualChallenge p s → le cut actualChallenge →
        Free.Includes seedP seedS p s →
        RankSlice.Slice p r u → RankSlice.Slice s r v →
        ∃ graph, Certificate h u v rows cut k columns q chosen old keyCut graph := by
  obtain ⟨bound,reject⟩ :=
    blocked best lower small atDegree denied visible bigger below
  refine ⟨bound,?_⟩
  intro cut after
  obtain ⟨keyCut,universe⟩ := keyUniverse cut columns
  refine ⟨keyCut,universe,?_⟩
  intro rows catalog challenge p s u v source enough keep left right
  exact build keyCut
    (fun z _ => reject cut after rows catalog challenge p s u v
      source enough keep left right z)

#print axioms keyUniverse
#print axioms KeyUniverse.catalogue
#print axioms blockedGraph
end LTF.RULES.RankTail.FiniteRefutation
