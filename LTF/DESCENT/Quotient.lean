import LTF.DESCENT.Reflect

/-! The raw predicates are on *all* representatives. No choice of
one name from each class is required for a cut. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M α β : Type} [Ops M] [IsPA M] {r : α → α → Prop} {s : β → β → Prop}
  {D : G.Level r} {F : G.Level s} {j : α → β} {A : G.Adj D F j}
  {L : World M D.World} {U : World M F.World}

structure Slices (A : G.Adj D F j) (L : World M D.World) (U : World M F.World) : Prop where
  lower : L.mem = D.mem
  upper : U.mem = F.mem
  lift : Elementary L U A.inc
  low : ∀ z, A.HighCut z
  high : ∀ P, Adjacent.Request U P → G.Slice s (F.Pull P)

namespace Slices
variable (a : Slices A L U)

def levels (a : Slices A L U) : Adjacent L U where
  inc := A.inc
  element := a.lift
  trace := by
    intro x y
    rw [a.lower,a.upper]
    exact A.trace x y
  boundary := by
    rw [a.upper]
    obtain ⟨t,h,_⟩ := A.boundary
    exact ⟨t,h⟩
  ext := by
    rw [a.upper]
    exact fun _ _ h => F.extensional h

theorem cuts : a.levels.Cuts := by
  constructor
  · intro P h
    rw [a.upper]
    exact F.separate (a.high P h)
  · intro z
    rw [a.lower,a.upper]
    exact D.separate (a.low z)

include a in
theorem four {b : B.Raw.A} {z q : M} (k : Kind b)
    (h : Runs b (pair z q) (num 1)) : L.Valid q :=
  a.levels.valid a.cuts k h

include a in
theorem foundationRow (x : D.World) (h : ∃ z, L.mem z x) :
    ∃ y, L.mem y x ∧ ∀ z, L.mem z y → ¬ L.mem z x := by
  rw [a.lower] at h ⊢
  apply D.foundation x _ h
  have p : (fun z => D.mem z x) = fun z => F.mem (A.inc z) (A.inc x) := by
    funext z
    exact propext (A.mem_iff z x).symm
  rw [p]
  exact a.low _

end Slices
end LTF.DESCENT
