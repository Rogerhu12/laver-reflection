import LTF.RULES.RankTailQuantifierFreeMask
import LTF.RULES.RankTailWindowObstruction

/-! Direct consumption by the least actual failed degree-window row.
The uniform challenge is selected before the response mask. After
the existing inst/self elimination, a quantifier-free true guard
excludes every actual same-key negative source of the target, even
when that source lies only in its own larger degree window. -/
namespace LTF.RULES.RankTail.LocalObstruction.Window
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h top plan n start seed bottom : M}

/-- The surviving row and both displayed keys are actual witnesses.
No later mask is promoted to Live, and no false target bit is
interpreted as a negative source. -/
theorem prepareQuantifierFreeFirst
    (lowerJoint : ∀ q, lt q top → Joint h q)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (requested : M) :
    ∃ threshold, le requested threshold ∧
      ∀ challenge, le threshold challenge →
      ∀ p s bound z raised chosen root rootEnv,
        Mask h challenge p s →
        Coded.Candidate h p s plan top bound z →
        ∀ first : First (edited h p plan top raised chosen z) h plan top,
          Truncate.Universal chosen →
          ¬ Windows.Source h s plan top chosen →
          WF root → Degree root raised →
          Key.Graph (num 0) rootEnv root chosen →
          lt raised first.degree →
          ∃ i a d key targetKey,
            WF a ∧ WF d ∧ Absent i a ∧
            Degree (atom 4 i (atom 3 a d)) first.degree ∧
            lt (pair (DistGeneral.code i a d) first.env) first.window ∧
            Key.Graph (num 0) first.env (atom 4 i (atom 3 a d)) key ∧
            Key.Graph (num 0) first.env (atom 4 i d) targetKey ∧
            Windows.Source h p plan top key ∧
            Truncate.Read (edited h p plan top raised chosen z)
              (atom 4 i (atom 3 a d)) first.env ∧
            Truncate.Read (edited h p plan top raised chosen z) a first.env ∧
            ¬ Truncate.Read (edited h p plan top raised chosen z)
              (atom 4 i d) first.env ∧
            (QuantifierFree.Form a →
              ¬ Windows.Source h s plan top targetKey) := by
  obtain ⟨threshold,enough,ready⟩ :=
    QuantifierFree.uniformWindowGuards lowerJoint built within atBottom
      (add requested bottom)
  have thresholdRoom : le bottom threshold :=
    le_trans (le_add_left requested bottom) enough
  refine ⟨threshold,le_trans (le_add_right requested bottom) enough,?_⟩
  intro challenge later p s bound z raised chosen root rootEnv
    source candidate first selected safe rootWF rootRank rootGraph higher
  have large : le bottom challenge := le_trans thresholdRoom later
  obtain ⟨i,a,d,key,wa,wd,fresh,rank,point,head,positive,
      major,condition,counter⟩ :=
    first.distribution candidate source built within atBottom large
      selected safe rootWF rootRank rootGraph higher
  obtain ⟨targetKey,target⟩ := Key.total first.env (atom 4 i d) (num 0)
  refine ⟨i,a,d,key,targetKey,wa,wd,fresh,rank,point,head,target,
    positive,major,condition,counter,?_⟩
  intro member negative
  have bottomPoint : lt (pair (DistGeneral.code i a d) first.env) bottom :=
    lt_of_lt_of_le point
      (built.belowFirst (le_trans (.inl first.below) within)
        first.atWindow atBottom)
  have noValue := ready p s (weakenBound source later)
    first.degree i a d first.env key targetKey
    first.below member wd fresh rank first.admitted bottomPoint
    head target positive negative
  exact noValue ((QuantifierFree.windowValue selected member).mp condition)

#print axioms prepareQuantifierFreeFirst
end LTF.RULES.RankTail.LocalObstruction.Window
