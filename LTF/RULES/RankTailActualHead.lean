import LTF.RULES.RankTailActualTruth
import LTF.RULES.RawFreeCases

/-! A universal which is true throughout a fixed history responds
in the same actual table family. No assertion of that universal in
a positive supporting mask is used. -/
namespace LTF.RULES.RankTail.RelativeResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h r seedP seedS historyCut current i body env : M}

theorem EventuallyTrue.self
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (source : EventuallyTrue F historyCut current (atom 4 i body) env)
    (wf : WF body) (typed : Assignment.Admissible (names h) env) :
    EventuallyTrue F historyCut current body env := by
  obtain ⟨bound,ready⟩ := source
  let point := pair (atom 4 i body) env
  refine ⟨add bound (S point),?_⟩
  intro cut fresh large good matching
  have above : le bound cut := le_trans (le_add_right bound (S point)) large
  have inside : lt point cut :=
    lt_of_lt_of_le (lt_succ_self point)
      (le_trans (le_add_left bound (S point)) large)
  obtain ⟨p,s,u,v,mask,keep,left,right,table⟩ := (actual _ _ good).1
  obtain ⟨row,checked,reads⟩ := table.1 (atom 4 i body) env typed inside
  have top := lt_succ_self (atom 4 i body)
  have headBit := (reads _ top).mpr (ready cut fresh above good matching)
  have bodyBit := checked.2.2.2.2.1 i body wf top headBit
  exact (reads body (lt_trans (Choice.rightSmall 4 i body) top)).mp bodyBit

/-- The threshold may depend on the actual value and its least
updated assignment. All such values are covered in the same F. -/
theorem Responds.ofHead
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (source : EventuallyTrue F historyCut current (atom 4 i body) env)
    (wf : WF body) (typed : Assignment.Admissible (names h) env) :
    Responds F h historyCut current i body env := by
  intro value updated domain step
  have whole := RawTree.wfAllIntro i wf
  have changed := Assignment.preserves typed domain step.1
  obtain ⟨key,original⟩ := Key.total env (atom 4 i body) (num 0)
  obtain ⟨other,moved⟩ := Key.total updated (atom 4 i body) (num 0)
  have same := Key.absentChange whole (RawTree.absentAllBound i body)
    step.1 original moved
  have transported := EventuallyTrue.sameKey actual source whole whole typed changed
    original (same.symm ▸ moved)
  exact EventuallyTrue.self actual transported wf changed

/-- The visible head bit is retained by every continuation matching
this history. A lone finite table without that history is insufficient. -/
theorem Responds.ofTruePrefix
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (small : lt (pair (atom 4 i body) env) historyCut)
    (yes : mark current (atom 4 i body) env)
    (wf : WF body) (typed : Assignment.Admissible (names h) env) :
    Responds F h historyCut current i body env :=
  Responds.ofHead actual (EventuallyTrue.ofPrefix small yes) wf typed

theorem falseOfNotResponds
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (small : lt (pair (atom 4 i body) env) historyCut)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (failed : ¬ Responds F h historyCut current i body env) :
    ¬ mark current (atom 4 i body) env :=
  fun yes => failed (Responds.ofTruePrefix actual small yes wf typed)

#print axioms EventuallyTrue.self
#print axioms Responds.ofHead
#print axioms Responds.ofTruePrefix
#print axioms falseOfNotResponds
end LTF.RULES.RankTail.RelativeResponses
