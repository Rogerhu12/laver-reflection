import LTF.RULES.RankTailWindowFiniteCounter
import LTF.RULES.RankTailWindowLaws

/-! False universals at or below the patch degree still come from
the original Best. Actual lower rows transport from the edited First;
the finite endpoint descent retains its genuine BadTail branches. -/
namespace LTF.RULES.RankTail.FiniteExit
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound z challenge raised chosen root rootEnv : M}
variable {seed n start bottom i body originEnv key r rows nodes points : M}

/-- The actual Counter uses exactly the failed row's edited reading. -/
theorem falseBelowPatch
    (first : LocalObstruction.Window.First
      (LocalObstruction.Window.edited h p plan top raised chosen z) h plan top)
    (best : Coded.Best h p s plan top bound z)
    (source : Mask h challenge p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (rootWF : WF root) (rootRank : Degree root raised)
    (rootGraph : Key.Graph (num 0) rootEnv root chosen)
    (higher : lt raised first.degree)
    (formed : WF body) (rank : Degree (atom 4 i body) r)
    (inside : le r raised)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (denied : ¬ Truncate.Read
      (LocalObstruction.Window.edited h p plan top raised chosen z)
      (atom 4 i body) originEnv) :
    FiniteTests.Counter
      (LocalObstruction.Window.edited h p plan top raised chosen z)
      h (prefixWitnessLimit nodes) i originEnv body := by
  have oldFalse : ¬ Truncate.Read (Coded.Terminal z) (atom 4 i body) originEnv := by
    intro yes
    exact denied ((WindowPatch.head (Coded.terminalDefined z) formed origin rank).mpr
      (.inl ⟨yes,.inl inside⟩))
  have earlier : ∀ j, lt j r → MajorWindow.Valid (Coded.Terminal z) h plan j := by
    intro j smaller
    have belowPatch : lt j raised := lt_of_lt_of_le smaller inside
    exact (WindowLaws.below (Coded.terminalDefined z)
      rootWF rootRank rootGraph belowPatch).mp
      (first.earlier j (lt_trans belowPatch higher))
  obtain ⟨value,updated,small,domain,next,oldCounter⟩ :=
    falseAtPrefix best source built within atBottom keys catalog budget formed rank
      (lt_of_le_of_lt inside (lt_trans higher first.below)) earlier
      origin point oldFalse
  obtain ⟨degree,bodyRank⟩ := KeyDegree.total body
  have member : RankBoolean.Hull raised body :=
    RankBoolean.base ⟨formed,degree,bodyRank,
      lt_of_lt_of_le (KeyDegree.forallBody formed rank bodyRank) inside⟩
  exact ⟨value,updated,small,domain,next,fun yes =>
    oldCounter ((WindowPatch.lowerRead (Coded.terminalDefined z)
      rootWF rootRank rootGraph member).mp yes)⟩

#print axioms falseBelowPatch
end LTF.RULES.RankTail.FiniteExit
