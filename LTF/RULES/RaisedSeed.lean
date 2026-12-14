import LTF.RULES.BinderRaise
import LTF.RULES.SeedRules

/-! The actual raised-key seed discharges key invariance and original
sign correctness. Rebuilding the first binder therefore restores its
whole distribution family while retaining raw equality substitutions. -/
namespace LTF.RULES.RaisedSeed
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {h i j e f a b c key chosen k t p s : M}

theorem invariant (h i e k t chosen : M) :
    SeedAlignment.KeyInvariant (BinderRaise.Seed h i e k t chosen) := by
  apply SeedAlignment.ofReading (P := BinderRaise.Truth h i e k t chosen)
  intro c f key wf graph
  have read : BinderRaise.Seed h i e k t chosen c f ↔
      BinderRaise.Read h i e k t chosen c f := by
    simp [BinderRaise.Seed,wf]
  exact read.trans (BinderRaise.readAt graph)

theorem correct (table : BinderFilter.Table h i e k t)
    (excluded : ∀ c f, WF c → Assignment.Admissible (names h) f →
      Key.Graph (num 0) f c chosen → ¬ Free.Negative (names h) (chart selector) c f) :
    GenericBinder.Correct h (BinderRaise.Seed h i e k t chosen) :=
  fun _ _ _ admitted =>
    ⟨BinderRaise.seedPositive table excluded admitted,
      BinderRaise.seedNegative table excluded admitted⟩

theorem rebuild (table : BinderFilter.Table h i e k t)
    (excluded : ∀ c f, WF c → Assignment.Admissible (names h) f →
      Key.Graph (num 0) f c chosen → ¬ Free.Negative (names h) (chart selector) c f)
    (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ u, SeedFilter.Table (BinderRaise.Seed h i e k t chosen) h i e cut u ∧
      Free.Compatible p s cut e u ∧
      BinderDistribution.SelfLaw i cut u ∧ BinderDistribution.DistLaw i cut u ∧
      BinderRules.InstLaw i cut u ∧ EqualityCompletion.Law cut u :=
  SeedRules.joint (BinderRaise.seedDefined h i e k t chosen)
    (correct table excluded) (invariant h i e k t chosen) old admitted i cut

/-- The exclusion premise is proved from a concrete true rule major
and antecedent. No global positivity is assigned to the antecedent. -/
theorem fromRule (table : BinderFilter.Table h i e k t)
    (admitted : Assignment.Admissible (names h) e)
    (wa : WF a) (wb : WF b) (absent : Absent j a)
    (small : lt (DistGeneral.code j a b) k)
    (major : bit t (atom 4 j (atom 3 a b))) (premise : bit t a)
    (target : Key.Graph (num 0) e (atom 4 j b) chosen)
    (old : Stable.Live (names h) (chart selector) p s) (cut : M) :
    ∃ u, SeedFilter.Table (BinderRaise.Seed h i e k t chosen) h i e cut u ∧
      Free.Compatible p s cut e u ∧
      BinderDistribution.SelfLaw i cut u ∧ BinderDistribution.DistLaw i cut u ∧
      BinderRules.InstLaw i cut u ∧ EqualityCompletion.Law cut u := by
  have excluded := (BinderRepair.fromBits table admitted wa wb absent small major premise).2
  exact rebuild table
    (fun c f wf valid graph => excluded c f chosen wf valid target graph)
    old admitted cut

#print axioms invariant
#print axioms rebuild
#print axioms fromRule
end LTF.RULES.RaisedSeed
