import LTF.RULES.RankTailLocalize
import LTF.RULES.RankTailNegative
import LTF.RULES.RankTailJoint

/-! A persistent negative universal has one actual permitted counter
which works at every challenge. The finite selector bound is fixed
before choosing a mask. Internal persistence then supplies strictly
lower-degree body certificates at that same actual least update.
No quantifier-free restriction or joint-completion premise is used
to extract the witness or recertify the negative singleton. -/
namespace LTF.RULES.RankTail.NegativeSource
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next chart)
open Tower (names selector)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h degree i a e x b p s : M}

def CounterStage (h degree i a e x b : M) :=
  names h x ∧ chart selector i a e x ∧
    ∃ f u v, Next e i x f ∧ Mask h b u v ∧
      RankPersistent.Closed degree u v ∧ LocalForces u v a f False

theorem counterStageDefined (h degree i a e : M) :
    Definable₂ (CounterStage h degree i a e) := by
  unfold Definable₂ CounterStage
  repeat' first
    | apply app₁ (Tower.defined h)
    | apply selectorDef
    | apply nextDef
    | apply maskDef h
    | apply app₂ (closedDefined degree)
    | apply localFalseDef
    | apply dt_var
    | apply dt_const
    | apply dp_and
    | apply dp_ex

/-- The returned counter is a real chart selector, including its
all-height domain permission. Its least update is fixed, and its
body support has actual extensions strictly below the parent degree. -/
theorem body
    (source : Live h p s) (marked : mark s (atom 4 i a) e)
    (rank : Degree (atom 4 i a) degree) :
    ∃ value updated u v, names h value ∧ chart selector i a e value ∧
      Next e i value updated ∧ RankedLive h degree u v ∧
      LocalForces u v a updated False := by
  let limit := Tower.lim (S (S (add e a)))
  have every (challenge : M) :
      ∃ value, lt value limit ∧ CounterStage h degree i a e value challenge := by
    obtain ⟨actualP,actualS,mask,keep⟩ := source challenge
    have negative := keep.2 (atom 4 i a) e marked
    obtain ⟨value,domain,allowed,updated,next,u,v,left,right,forced⟩ :=
      ((mask (atom 4 i a) e (.inr negative)).2.2.2
        i a degree rfl rank).2 negative
    exact ⟨value,((Tower.eligible i a e value).mp allowed).1,
      domain,allowed,updated,u,v,next,mask.clip left right,
      RankPersistent.closed left right,forced⟩
  have lower (value challenge smaller : M) (small : le smaller challenge) :
      CounterStage h degree i a e value challenge →
        CounterStage h degree i a e value smaller := by
    rintro ⟨domain,allowed,updated,u,v,next,mask,closed,forced⟩
    exact ⟨domain,allowed,updated,u,v,next,weakenBound mask small,closed,forced⟩
  obtain ⟨value,_,persistent⟩ :=
    Choice.persistent (counterStageDefined h degree i a e) lower limit every
  obtain ⟨domain,allowed,updated,_,_,next,_,_,_⟩ := persistent (num 0)
  have bad (challenge : M) : ∃ u v, Mask h challenge u v ∧
      RankPersistent.Closed degree u v ∧ LocalForces u v a updated False := by
    obtain ⟨_,_,other,u,v,step,mask,closed,forced⟩ := persistent challenge
    have same : other = updated := Choice.nextUnique step next
    subst other
    exact ⟨u,v,mask,closed,forced⟩
  obtain ⟨u,v,ranked,forced⟩ := extractFalse bad
  exact ⟨value,updated,u,v,domain,allowed,next,ranked,forced⟩

/-- A true negative source can be replaced by a pure singleton at
its own universal rank, even when its body mixes quantified signs. -/
theorem singleton
    (source : Live h p s) (marked : mark s (atom 4 i a) e)
    (rank : Degree (atom 4 i a) degree) :
    ∃ one, RankedLive h (S degree) (num 0) one ∧
      mark one (atom 4 i a) e ∧
      LocalForces (num 0) one (atom 4 i a) e False := by
  obtain ⟨value,updated,u,v,domain,allowed,next,lower,forced⟩ :=
    body source marked rank
  have bad (challenge : M) : ∃ lowP lowS, Mask h challenge lowP lowS ∧
      RankPersistent.Closed degree lowP lowS ∧
      LocalForces lowP lowS a updated False := by
    obtain ⟨lowP,lowS,mask,keep,closed⟩ := lower challenge
    exact ⟨lowP,lowS,mask,closed,forced.mono keep⟩
  obtain ⟨one,_,hit,denied,ranked⟩ :=
    negativeLower (NormImages.wfAll (source.formed (.inr marked)))
      rank domain allowed next bad
  exact ⟨one,ranked,hit,denied⟩

/-- Opposite actual source signs already contradict joint completion
at the strict parent degree. Both forces are compared in one real
body table at the same actual selected assignment. -/
theorem separate
    (source : Live h p s) (rank : Degree (atom 4 i a) degree)
    (joint : Joint h degree) (typed : Assignment.Admissible (names h) e)
    (yes : mark p (atom 4 i a) e) (no : mark s (atom 4 i a) e) : False := by
  obtain ⟨value,updated,u,v,domain,_,next,negative,denied⟩ :=
    body source no rank
  obtain ⟨lowP,lowS,positive,forced⟩ :=
    positiveBody source yes rank domain next
  obtain ⟨commonP,commonS,common,keepNegative,keepPositive⟩ :=
    negative.merge positive
  obtain ⟨table,actual⟩ :=
    localCompletion (fun cut => joint commonP commonS common cut)
      (Assignment.preserves typed domain next.1) (S a)
  exact ((denied.mono keepNegative) table actual).mp
    (((forced.mono keepPositive) table actual).mpr trivial)

#print axioms counterStageDefined
#print axioms body
#print axioms singleton
#print axioms separate
end LTF.RULES.RankTail.NegativeSource
