import LTF.CHOICE.CodeGlobal
import LTF.CHOICE.TapeRank
import LTF.CHOICE.LiftValid

namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop} {x y d b : X} {i j k u : Nat}

macro "code_logic" : tactic =>
  `(tactic| repeat' first
    | exact Coded.mem
    | exact Coded.eq
    | exact Coded.reads
    | exact Coded.maps
    | exact Coded.op
    | apply Coded.iff'
    | apply Coded.both
    | apply Coded.either
    | apply Coded.neg
    | apply Coded.imp
    | apply Coded.ex
    | apply Coded.all)

theorem Coded.transitive : Coded (fun r a => Closed r (a i)) := by
  unfold Closed
  code_logic

theorem Coded.ordinal : Coded (fun r a => Ordinal r (a i)) := by
  unfold Ordinal
  apply Coded.both Coded.transitive
  apply Coded.both
  · apply Coded.all
    exact Coded.imp Coded.mem Coded.transitive
  code_logic

theorem Coded.limit : Coded (fun r a => Limit r (a i)) := by
  unfold Limit
  apply Coded.both Coded.ordinal
  unfold EmptyAt
  code_logic

theorem Coded.sub : Coded (fun r a => Sub r (a i) (a j)) := by
  unfold G.Sub
  code_logic

theorem Coded.next : Coded (fun r a => Next r (a i) (a j)) := by
  unfold Next
  code_logic

theorem Coded.rankStage : Coded (fun r a => RankStage r (a i) (a j)) := by
  unfold RankStage
  apply Coded.ex
  apply Coded.ex
  apply Coded.both Coded.next
  apply Coded.both
  · code_logic
  apply Coded.both
  · code_logic
  apply Coded.both Coded.reads
  unfold G.Sub
  code_logic

theorem Coded.ordered : Coded (fun r a => Lift.Iteration.Ordered r (a i) (a j)) := by
  unfold Lift.Iteration.Ordered
  code_logic

def Check (r : X → X → Prop) (b x y : X) :=
  ∃ f, (∀ z w, Reads r f z w → (∀ v, r v z → ∃ t, Reads r f v t) ∧
    (∀ u, r u w ↔ ∃ a c p, r a z ∧ Reads r f a c ∧ r p b ∧ OP r c p u)) ∧
      Reads r f x y

theorem checkIff (P : Poset r) (B : Base r) (x y : X) :
    Check r P.base x y ↔ P.checkName B x = y :=
  ⟨fun h => Recursion.unique B (P.checkRule B) (P.checkValue B x) h,
    fun e => e ▸ P.checkValue B x⟩

theorem Coded.check : Coded (fun r a => Check r (a i) (a j) (a k)) := by
  unfold Check
  apply Coded.ex
  apply Coded.both _ Coded.reads
  apply Coded.all
  apply Coded.all
  apply Coded.imp Coded.reads
  apply Coded.both <;> code_logic

#print axioms Coded.check
end LTF.CHOICE.Syntax
