import LTF.RULES.RankTailFiniteTests
import LTF.RULES.RankTailFiniteMarked
import LTF.RULES.RankTailWindowSources

/-! A negative endpoint of a finite universal test is a real source
marker. Its selector supplies one actual witness, and its strict
body force is consumed in the same lower table used by the test.
The point budget depends on the fixed bottom window, not the later
Mask code. -/
namespace LTF.RULES.RankTail.FiniteTests
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h seed n start plan top bottom points challenge p s u v r t : M}
variable {i body originEnv key q : M}

/-- Window sources already have a uniform source-point bound.
The least update at every possible selected value is therefore
covered by the preselected two-root query box. -/
theorem negativeCounter
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (windows : le top n) (first : Lookup plan (num 0) bottom)
    (box : Windows.Box bottom points)
    (source : Mask h challenge p s)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (table : GlobalFiniteTable h u v points t)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) points → (Read P c e ↔ mark t c e))
    (formed : WF body)
    (rank : Degree (atom 4 i body) q) (within : le q r)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (small : lt (pair (atom 4 i body) originEnv) bottom)
    (negative : Windows.Source h s plan top key) :
    Counter P h (prefixWitnessLimit bottom) i originEnv body := by
  obtain ⟨otherBody,otherEnv,window,marked,otherWF,typed,
      otherRank,smaller,atWindow,point,otherGraph⟩ :=
    Windows.universalSource negative origin rank
  have room : le q n := le_trans (.inl smaller) windows
  have sourceSmall : lt (pair (atom 4 i otherBody) otherEnv) bottom :=
    lt_of_lt_of_le point (built.belowFirst room atWindow first)
  obtain ⟨value,domain,selected,otherUpdate,otherNext,forced⟩ :=
    ((source (atom 4 i otherBody) otherEnv (.inr marked)).2.2.2
      i otherBody q rfl otherRank).2 marked
  obtain ⟨updated,next⟩ := Choice.nextExists originEnv i value
  have limits := box i body otherBody originEnv otherEnv small sourceSmall
    value selected updated otherUpdate next otherNext
  have otherTyped := Assignment.preserves typed domain otherNext.1
  have denied : ¬ mark t otherBody otherUpdate := fun yes =>
    (table.forces otherTyped limits.2.2
      (FiniteMarked.TailForces.onHigher forced within left right)).mp yes
  obtain ⟨bodyKey,originalBody,negativeBody⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads formed origin otherGraph next otherNext
  refine ⟨value,updated,limits.1,domain,next,?_⟩
  intro yes
  have falseRead : Read P otherBody otherUpdate :=
    (Patch.readAt negativeBody).mpr ((Patch.readAt originalBody).mp yes)
  exact denied ((matching otherBody otherUpdate otherWF otherTyped limits.2.2).mp falseRead)

/-- The actual box is chosen before the response Mask. All later
negative endpoints in the same plan use this one value/query budget. -/
theorem negativeBudget (bottom : M) :
    ∃ points, Windows.Box bottom points :=
  queryBox bottom

#print axioms negativeCounter
#print axioms negativeBudget
end LTF.RULES.RankTail.FiniteTests
