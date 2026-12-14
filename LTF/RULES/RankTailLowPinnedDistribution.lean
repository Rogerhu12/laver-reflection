import LTF.RULES.RankTailLowPinnedSource
import LTF.RULES.RankTailCodedSource

/-! The actual low-pinned maximum supplies a positive source at its
first failed degree. Current candidate signs and the earlier windows
then discharge both direct counterrequests. The resulting distribution
may be a different row at that same first degree. -/
namespace LTF.RULES.RankTail.LowPinned
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound floor initial z b : M}

/-- This is a concrete same-Mask distribution obstruction. No
source-existence assumption or fixed-patch shape remains. -/
theorem Best.sourceDistribution
    {seed n start bottom : M}
    (best : Best h p s plan top bound floor initial z)
    (first : LocalObstruction.Window.First (Coded.Terminal z) h plan top)
    (above : lt floor first.degree)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (large : le bottom b) :
    ∃ i a d env window key, Lookup plan first.degree window ∧
      lt (pair (DistGeneral.code i a d) env) window ∧
      Assignment.Admissible (names h) env ∧
      WF a ∧ WF d ∧ Absent i a ∧
      Degree (atom 4 i (atom 3 a d)) first.degree ∧
      Key.Graph (num 0) env (atom 4 i (atom 3 a d)) key ∧
      Windows.Source h p plan top key ∧
      Truncate.Read (Coded.Terminal z) (atom 4 i (atom 3 a d)) env ∧
      Truncate.Read (Coded.Terminal z) a env ∧
      ¬ Truncate.Read (Coded.Terminal z) (atom 4 i d) env := by
  obtain ⟨key,represented,origin,bad⟩ := best.sourceBadAtFirst first above
  obtain ⟨i,a,d,env,window,lookup,point,typed,wa,wd,fresh,rank,
    head,yes,condition,no⟩ :=
    best.member.badTailDistribution source built within atBottom large
      first.earlier represented origin bad
  exact ⟨i,a,d,env,window,key,lookup,point,typed,wa,wd,fresh,rank,
    head,origin,yes,condition,no⟩

/-- Retarget the least-failure record to the supplied source row,
retaining its actual degree and all earlier window validity. -/
theorem Best.sourceFirst
    {seed n start bottom : M}
    (best : Best h p s plan top bound floor initial z)
    (first : LocalObstruction.Window.First (Coded.Terminal z) h plan top)
    (above : lt floor first.degree)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (large : le bottom b) :
    ∃ replacement : LocalObstruction.Window.First (Coded.Terminal z) h plan top,
      replacement.degree = first.degree ∧
      ∃ i a d key, replacement.code = DistGeneral.code i a d ∧
        WF a ∧ WF d ∧ Absent i a ∧
        Degree (atom 4 i (atom 3 a d)) replacement.degree ∧
        Key.Graph (num 0) replacement.env (atom 4 i (atom 3 a d)) key ∧
        Windows.Source h p plan top key ∧
        Truncate.Read (Coded.Terminal z) (atom 4 i (atom 3 a d)) replacement.env ∧
        Truncate.Read (Coded.Terminal z) a replacement.env ∧
        ¬ Truncate.Read (Coded.Terminal z) (atom 4 i d) replacement.env := by
  obtain ⟨i,a,d,env,window,key,lookup,point,typed,wa,wd,fresh,rank,
    head,origin,yes,condition,no⟩ :=
    best.sourceDistribution first above source built within atBottom large
  let replacement : LocalObstruction.Window.First (Coded.Terminal z) h plan top :=
    ⟨first.degree,DistGeneral.code i a d,env,window,
      first.below,lookup,point,typed,
      .inr (.inl ⟨i,a,d,lt_succ_self _,wa,wd,fresh,rank,yes,condition,no⟩),
      first.earlier⟩
  exact ⟨replacement,rfl,i,a,d,key,rfl,wa,wd,fresh,rank,head,origin,yes,condition,no⟩

#print axioms Best.sourceDistribution
#print axioms Best.sourceFirst
end LTF.RULES.RankTail.LowPinned
