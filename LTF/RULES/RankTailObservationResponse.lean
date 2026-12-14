import LTF.RULES.RankTailActualHead
import LTF.RULES.RankTailObservationPatch

/-! The protected branch has a genuine response in the old actual
family whenever its visible key is read by the fixed old history.
This does not transport that response to a modified image family. -/
namespace LTF.RULES.RankTail.ObservationPatch
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop} {P : M → Prop}
variable {h r seedP seedS nodes historyCut current priority i body env key : M}

/-- A protected head may be displayed outside the visible window.
Its visible same-key representative supplies the actual retained bit;
coherence then transports eventual truth to this displayed head. -/
theorem respondsOfVisibleHead
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (reading : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) nodes → (Truncate.Read P c e ↔ mark current c e))
    (room : le nodes historyCut)
    (visible : Visible h nodes key)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (origin : Key.Graph (num 0) env (atom 4 i body) key)
    (yes : Truncate.Read P (atom 4 i body) env) :
    RelativeResponses.Responds F h historyCut current i body env := by
  obtain ⟨c,e,formed,admitted,small,representative⟩ := visible
  have before : Truncate.Read P c e :=
    (Truncate.readAt representative).mpr ((Truncate.readAt origin).mp yes)
  have fixed : mark current c e := (reading c e formed admitted small).mp before
  have source : RelativeResponses.EventuallyTrue F historyCut current c e :=
    RelativeResponses.EventuallyTrue.ofPrefix (lt_of_lt_of_le small room) fixed
  have transported := RelativeResponses.EventuallyTrue.sameKey actual source
    formed (RawTree.wfAllIntro i wf) admitted typed representative origin
  exact RelativeResponses.Responds.ofHead actual transported wf typed

theorem respondsOfProtectedHead
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (reading : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) nodes → (Truncate.Read P c e ↔ mark current c e))
    (room : le nodes historyCut)
    (kept : Protected h nodes priority key)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (origin : Key.Graph (num 0) env (atom 4 i body) key)
    (yes : Truncate.Read P (atom 4 i body) env) :
    RelativeResponses.Responds F h historyCut current i body env :=
  respondsOfVisibleHead actual reading room kept.1 wf typed origin yes

#print axioms respondsOfVisibleHead
#print axioms respondsOfProtectedHead
end LTF.RULES.RankTail.ObservationPatch
