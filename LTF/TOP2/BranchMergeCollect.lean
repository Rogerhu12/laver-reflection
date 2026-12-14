import LTF.TOP2.BranchCollect
import LTF.TOP2.BranchMergePull

/-!
# Collection through the matching quotient

Collection on raw objects is used without any uniqueness assumption.
For a member of a class take an actual representative from the domain.
For a possible output choose any representative. Project the raw set
of witnesses once for the whole domain.
-/
namespace LTF.TOP2.Branch.Merge.Base
open LTF.B.Fm (Holds setAt)
variable {α : Type} {r : α → α → Prop} (L : Base r)

theorem collect (R : L.World → L.World → Prop)
    (h : Collect r (fun x y => R (L.cls x) (L.cls y))) : Collect L.mem R := by
  intro A
  obtain ⟨a,rfl⟩ := L.rep A
  obtain ⟨b,row⟩ := h a
  refine ⟨L.cls b,?_⟩
  intro X Y hx test
  obtain ⟨x,xa,rfl⟩ := L.mem_cls.mp hx
  obtain ⟨y,rfl⟩ := L.rep Y
  obtain ⟨z,hz,p⟩ := row x y xa test
  exact ⟨L.cls z,L.edge hz,p⟩

theorem atTwo (p : B.Fm) (θ : Nat → α) (x y : α) :
    Holds r (setAt (setAt θ 0 x) 1 y) (pull p) ↔
      Holds L.mem (setAt (setAt (L.cls ∘ θ) 0 (L.cls x)) 1 (L.cls y)) p := by
  rw [L.atPull,L.update,L.update]

theorem collects {p : B.Fm} (h : Collects r (pull p)) : Collects L.mem p := by
  intro θ
  obtain ⟨η,rfl⟩ := L.assign θ
  apply L.collect
  intro a
  obtain ⟨b,g⟩ := h η a
  refine ⟨b,?_⟩
  intro x y hx test
  obtain ⟨z,hz,t⟩ := g x y hx ((L.atTwo p η x y).mpr test)
  exact ⟨z,hz,(L.atTwo p η x z).mp t⟩

#print axioms collect
#print axioms atTwo
#print axioms collects
end LTF.TOP2.Branch.Merge.Base
