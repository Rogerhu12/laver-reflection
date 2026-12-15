import LTF.H6.FreeGen
import LTF.RULES.LiveFinite
import LTF.RULES.RankBoolean
import LTF.RULES.SeedFilter

/-! Actual one-step counter branches. Failure of original positive
universality gives a genuine least assignment update with nonpositive
body. Each body counter table can retain any fixed original live
support, and finite signed requests may be collected before that table
is chosen. A false table bit is never promoted to a global negative sign. -/
namespace LTF.RULES.CounterBranch
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]
variable {D : M → Prop} {W : Choice.Choices M}
variable {h i c e p s cut bound : M}

/-- This uses the actual original generalization theorem. The witness
is an internal domain value and its least update, not a fresh constant
from outside the PA model. -/
theorem counter
    (no : ¬ Free.Positive (names h) (chart selector) (atom 4 i c) e) :
    ∃ z, names h z ∧ ∃ f, Next e i z f ∧
      ¬ Free.Positive (names h) (chart selector) c f := by
  apply Classical.byContradiction
  intro none
  apply no
  apply Free.genAt i
  intro z domain f next
  apply Classical.byContradiction
  exact fun bad => none ⟨z,domain,f,next,bad⟩

theorem falseTable (live : Stable.Live D W p s)
    (no : ¬ Free.Positive D W c e) :
    ∃ t, Free.Compatible p s (S c) e t ∧ ¬ bit t c := by
  apply Classical.byContradiction
  intro none
  apply no
  apply live.positive
  intro t table
  apply iff_of_true
  · apply Classical.byContradiction
    exact fun denied => none ⟨t,table,denied⟩
  · trivial

/-- Extending the Boolean table preserves the particular false bit
and the whole live support. The chosen cutoff is unrestricted. -/
theorem falseAt (live : Stable.Live D W p s)
    (no : ¬ Free.Positive D W c e) (cut : M) :
    ∃ t, Free.Compatible p s cut e t ∧ ¬ bit t c := by
  obtain ⟨t,table,denied⟩ := falseTable live no
  obtain ⟨u,full,keep⟩ := Free.extendCut table cut
    (fun _ hit => live.leaf hit) (fun _ _ yes no => live.separate yes no)
  exact ⟨u,full,fun yes => denied ((keep c (lt_succ_self c)).mpr yes)⟩

/-- Any internally coded finite collection of actual old positive
and negative requests is met by the same counter table at this
assignment. No signs are inferred from the requested Boolean pattern. -/
theorem requestedFalse (old : Stable.Live (names h) (chart selector) p s)
    (yes no : M)
    (positive : ∀ a f, mark yes a f →
      Free.Positive (names h) (chart selector) a f)
    (negative : ∀ a f, mark no a f →
      Free.Negative (names h) (chart selector) a f)
    (bad : ¬ Free.Positive (names h) (chart selector) c e) (cut : M) :
    ∃ u v t, Stable.Live (names h) (chart selector) u v ∧
      Free.Includes p s u v ∧ Free.Compatible u v cut e t ∧ ¬ bit t c ∧
      (∀ a, lt a cut → mark yes a e → bit t a) ∧
      (∀ a, lt a cut → mark no a e → ¬ bit t a) := by
  obtain ⟨u,v,live,keep,posForce,negForce⟩ :=
    Stable.Finite.collectSigned old yes no positive negative
  obtain ⟨t,table,denied⟩ := falseAt live bad cut
  exact ⟨u,v,t,live,keep,table,denied,
    fun a small hit => (posForce a e hit t (table.atCode small)).mpr trivial,
    fun a small hit bitAt => (negForce a e hit t (table.atCode small)).mp bitAt⟩

/-- The actual update stays admissible. All branch tables use support
strictly below the original quantifier's structural degree, while
preserving every original forced Boolean combination of such leaves. -/
theorem ranked (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e)
    (wf : LTF.LA2.Checker.WF c)
    (degree : KeyDegree.Degree (atom 4 i c) bound)
    (no : ¬ Free.Positive (names h) (chart selector) (atom 4 i c) e)
    (cut : M) :
    ∃ z f u v t, names h z ∧ Next e i z f ∧
      Assignment.Admissible (names h) f ∧
      RankSlice.Family bound c ∧
      RankSlice.Slice p bound u ∧ RankSlice.Slice s bound v ∧
      RankPersistent.RankedLive (names h) (chart selector) bound u v ∧
      Free.Compatible u v cut f t ∧ ¬ bit t c ∧
      ∀ a (P : Prop), lt a cut → RankBoolean.Hull bound a →
        Free.Forces p s a f P → (bit t a ↔ P) := by
  obtain ⟨z,domain,f,next,bad⟩ := counter no
  have valid := Assignment.preserves admitted domain next.1
  obtain ⟨rank,child⟩ := KeyDegree.total c
  have lower : RankSlice.Family bound c :=
    ⟨wf,rank,child,KeyDegree.forallBody wf degree child⟩
  obtain ⟨u,v,left,right,live,keep⟩ := RankBoolean.prepare old bound
  obtain ⟨t,table,denied⟩ := falseAt live.live bad cut
  exact ⟨z,f,u,v,t,domain,next,valid,lower,left,right,live,table,denied,
    fun a P small member forced =>
      keep a f P member forced t (table.atCode small)⟩

/-- A false universal in an actual rebuilt filter gives the same
counter branch. Only the already proved original-sign correctness of
that filter is used; its false bit is not called an old negative sign. -/
theorem fromFilter {seed : M → M → Prop} {j t : M}
    (defined : Definable₂ seed) (correct : GenericBinder.Correct h seed)
    (table : SeedFilter.Table seed h j e cut t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (atom 4 i c) cut) (denied : ¬ bit t (atom 4 i c)) :
    ∃ z, names h z ∧ ∃ f, Next e i z f ∧
      Assignment.Admissible (names h) f ∧
      ¬ Free.Positive (names h) (chart selector) c f := by
  have no : ¬ Free.Positive (names h) (chart selector) (atom 4 i c) e :=
    fun positive => denied ((table.read small).mpr
      ((GenericBinder.sound defined correct table.2.2.2 small
        (BinderEval.exceptRefl j e) admitted).1 positive))
  obtain ⟨z,domain,f,next,bad⟩ := counter no
  exact ⟨z,domain,f,next,Assignment.preserves admitted domain next.1,bad⟩

#print axioms counter
#print axioms falseAt
#print axioms requestedFalse
#print axioms ranked
#print axioms fromFilter
end LTF.RULES.CounterBranch
