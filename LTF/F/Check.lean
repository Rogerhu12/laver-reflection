import LTF.F.LinkedCover
import LTF.F.Fair
import LTF.F.Sweep
import LTF.F.Finite
import LTF.F.Block
import LTF.F.Group
import LTF.F.Packet
import LTF.F.Stages
import LTF.F.Marks
import LTF.F.Spine
import LTF.F.Saturation
import LTF.F.Strong
import LTF.F.Omega
import LTF.F.Endpoint
import LTF.F.Selection
import LTF.F.Extension
import LTF.F.Paths

namespace LTF.F.Check
open Bounded

example : Trials.code [0,0] = 3 := rfl
example : Trials.code [1,0] = 6 := rfl

/-- The bound is vacuous on an empty block. -/
example : Hit (.eq .zero .zero) 0 [] 0 :=
  ⟨[], rfl, by simp, rfl⟩

/-- The code of this witness list is 6. Both entries are below 2. -/
example : Hit (.conj (.eq (.var 0) (.var 2)) (.lt (.var 1) (.var 0))) 2 [1] 2 := by
  refine ⟨[1,0], rfl, ?_, rfl, ?_⟩
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> decide
  · exact Nat.zero_lt_succ 0

example : ¬ Hit (.eq (.var 0) (.var 1)) 1 [2] 2 := by
  rintro ⟨ys, len, small, he⟩
  cases ys with
  | nil => cases len
  | cons x xs =>
    have e : xs = [] := by
      cases xs with
      | nil => rfl
      | cons y ys => cases len
    subst xs
    change x = 2 at he
    exact (Nat.ne_of_lt (small x (by simp))) he

def run (k r : Nat) := k ≤ r
def val (_ x : Nat) := x

theorem standard : Laws std run val where
  zero := always (fun _ => rfl)
  succ _ := always (fun _ => rfl)
  add _ _ := always (fun _ => rfl)
  mul _ _ := always (fun _ => rfl)
  pow _ _ := always (fun _ => rfl)
  eq _ _ := always (fun _ => Iff.rfl)
  lt _ _ := always (fun _ => Iff.rfl)
  task t p e w := by
    by_cases h : truth std (.bex t p) e
    · obtain ⟨i,hi,ht⟩ := h
      refine ⟨i, always ?_⟩
      intro r eq _
      change w = term std e t at eq
      subst w
      exact ⟨hi,ht⟩
    · exact ⟨0, always (fun _ _ hp => (h hp).elim)⟩

/-- The leading witness has value 3. The bounded witness is 2. -/
def body : B := .bex (.var 0) (.eq (.succ (.var 0)) (.var 1))

example : ∃ j, 5 ≤ j ∧ ∃ r, run j r ∧ Hit body 1 [4,7] r := by
  refine readback standard (fun k => ⟨k,Nat.le_refl k⟩) id
    (fun x => ⟨x+1, fun _ hk _ hr => Nat.le_trans hk hr⟩) body 1 [4,7] ?_ 5
  exact ⟨3,2, Nat.lt_succ_self 2, rfl⟩

#check Internal.Fair.serve
#check Internal.Sweep.allStages
#print axioms Internal.Sweep.allStages
#print axioms Internal.Finite.reflection
#check Internal.Finite.uniform
#print axioms Internal.Finite.uniform
#check Internal.Chase.terminal
#check Internal.Block.transfer
#print axioms Internal.Block.transfer
#check Internal.Group.test
#print axioms Internal.Group.masks
#check Internal.Packet.close
#print axioms Internal.Packet.close
#check Internal.Stages.every
#print axioms Internal.Stages.merge
#check Marks.transfer
#print axioms Marks.transfer
#check Spine.suffix
#print axioms Spine.prefixBound
#check Internal.Paths.all
#print axioms Internal.Paths.all
#check Internal.Triple.reduce
#print axioms Internal.Triple.Component.trialLevel
#print axioms Internal.Triple.reduce
#check Omega.Bottom.returnBlock
#check Endpoint.reflect
#check Schedule.elementary
#check Internal.Trace.atValue
#check Internal.Triple.uniform
#print axioms standard
#print axioms Schedule.elementary
#print axioms noFailure
#print axioms Internal.Code.strong
#print axioms Internal.Triple.uniform

end LTF.F.Check
