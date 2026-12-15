import LTF.RULES.RankTailPinnedTruth
import LTF.RULES.RawFreeCases

/-! A true visible universal already responds in the same actual
family. Coherence transports its head across its bound variable's
update, and the actual checked self rule then supplies the body. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut
  limit graph positive negative historyCut current i body env : M}

theorem EventuallyTrue.self
    (source : EventuallyTrue h r seedP seedS k old l base rows goalCut
      columns q chosen keyCut limit graph positive negative historyCut current
      (atom 4 i body) env)
    (wf : WF body) (typed : Assignment.Admissible (names h) env) :
    EventuallyTrue h r seedP seedS k old l base rows goalCut
      columns q chosen keyCut limit graph positive negative historyCut current body env := by
  obtain ⟨bound,ready⟩ := source
  let point := pair (atom 4 i body) env
  refine ⟨add bound (S point),?_⟩
  intro cut fresh large good matching
  have above : le bound cut := le_trans (le_add_right bound (S point)) large
  have inside : lt point cut :=
    lt_of_lt_of_le (lt_succ_self point)
      (le_trans (le_add_left bound (S point)) large)
  obtain ⟨p,s,u,v,mask,keep,left,right,table⟩ := good.atomic.1
  obtain ⟨row,checked,reads⟩ := table.1 (atom 4 i body) env typed inside
  have top := lt_succ_self (atom 4 i body)
  have headBit := (reads _ top).mpr (ready cut fresh above good matching)
  have bodyBit := checked.2.2.2.2.1 i body wf top headBit
  exact (reads body (lt_trans (Choice.rightSmall 4 i body) top)).mp bodyBit

theorem Responds.ofHead
    (source : EventuallyTrue h r seedP seedS k old l base rows goalCut
      columns q chosen keyCut limit graph positive negative historyCut current
      (atom 4 i body) env)
    (wf : WF body) (typed : Assignment.Admissible (names h) env) :
    Responds h r seedP seedS k old l base rows goalCut
      columns q chosen keyCut limit graph positive negative historyCut current i body env := by
  intro value updated domain step
  have whole := RawTree.wfAllIntro i wf
  have changed := Assignment.preserves typed domain step.1
  obtain ⟨key,original⟩ := Key.total env (atom 4 i body) (num 0)
  obtain ⟨other,moved⟩ := Key.total updated (atom 4 i body) (num 0)
  have same := Key.absentChange whole (RawTree.absentAllBound i body)
    step.1 original moved
  have transported := EventuallyTrue.sameKey source whole whole typed changed
    original (same.symm ▸ moved)
  exact EventuallyTrue.self transported wf changed

theorem Responds.ofTruePrefix
    (small : lt (pair (atom 4 i body) env) historyCut)
    (yes : mark current (atom 4 i body) env)
    (wf : WF body) (typed : Assignment.Admissible (names h) env) :
    Responds h r seedP seedS k old l base rows goalCut
      columns q chosen keyCut limit graph positive negative historyCut current i body env :=
  Responds.ofHead (EventuallyTrue.ofPrefix small yes) wf typed

theorem falseOfNotResponds
    (small : lt (pair (atom 4 i body) env) historyCut)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (failed : ¬ Responds h r seedP seedS k old l base rows goalCut
      columns q chosen keyCut limit graph positive negative historyCut current i body env) :
    ¬ mark current (atom 4 i body) env :=
  fun yes => failed (Responds.ofTruePrefix small yes wf typed)

#print axioms EventuallyTrue.self
#print axioms Responds.ofHead
#print axioms Responds.ofTruePrefix
#print axioms falseOfNotResponds
end LTF.RULES.RankTail.FiniteRefutation.Pinned
