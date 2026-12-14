import LTF.TOP2.BranchPrograms

/-!
# Using one three-slot replacement matrix on the branch

Read the input and output at slots zero and one. The remaining
parameter stays at slot two through each shadowing of slot one.
The auxiliary names are those of the original replacement formula.
-/
namespace LTF.TOP2.Branch.Bill
open LTF.B (Fm ZAx)
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers
variable {α : Type} {r : α → α → Prop}

private theorem unclose {p : Fm} {n : Nat} {θ : Nat → α}
    (h : Holds r θ (bindBelow p n)) : Holds r θ p := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [bindBelow] at h
    split at h
    · have e : setAt θ n (θ n) = θ := by
        funext i
        by_cases d : i = n <;> simp [setAt,d]
      have t : Holds r (setAt θ n (θ n)) (bindBelow p n) := h (θ n)
      rw [e] at t
      exact ih t
    exact ih h

private theorem spanPos (p : Fm) : 0 < span p := by
  induction p with
  | eq i j | mem i j => simp [span]
  | neg p ih => exact ih
  | imp p q ih jh => rw [span]; omega
  | all i p ih => rw [span]; omega

private theorem outputAt (p : Fm) (P : α → α → α → Prop)
    (test : ∀ θ, Holds r θ p ↔ P (θ 2) (θ 0) (θ 1)) (θ : Nat → α)
    (result : ∃ y, P (θ 2) (θ 0) y ∧ ∀ z, P (θ 2) (θ 0) z → z = y) :
    Holds r θ (uniqueOutput p) := by
  let j := span p + 4
  have h0 : 0 ≠ j := by unfold j; omega
  have h2 : 2 ≠ j := by unfold j; omega
  have hj : j ≠ 1 := by unfold j; omega
  obtain ⟨y,g,uniq⟩ := result
  change Holds r θ (exF 1 (andF p (exF j (andF (.eq j 1)
    (.all 1 (.imp p (.eq 1 j)))))))
  rw [B.holds_exF]
  refine ⟨y,?_⟩
  rw [B.holds_andF,B.holds_exF]
  refine ⟨(test _).mpr ?_,y,?_⟩
  · simpa [setAt] using g
  rw [B.holds_andF]
  refine ⟨?_,?_⟩
  · simp [Holds,setAt,hj]
  intro z a
  have f := (test _).mp a
  simp [setAt,h0,h2] at f
  simpa [Holds,setAt,hj] using uniq z f

/-- The parameter C is independent of the domain D and can lie
outside it. The only functionality needed is on D. -/
theorem replaceAt (p : Fm) (P : α → α → α → Prop)
    (test : ∀ θ, Holds r θ p ↔ P (θ 2) (θ 0) (θ 1))
    (valid : B.Valid r (ZAx.repl p).form) (C D : α)
    (fn : ∀ x, r x D → ∃ y, P C x y ∧ ∀ z, P C x z → z = y) :
    G.Row r (fun y => ∃ x, r x D ∧ P C x y) := by
  let a := span p + 2
  let b := a + 1
  have low : 2 < a := by have pos := spanPos p; unfold a; omega
  have a0 : a ≠ 0 := by omega
  have a1 : a ≠ 1 := by omega
  have a2 : 2 ≠ a := by omega
  have b1 : b ≠ 1 := by unfold b; omega
  have b2 : 2 ≠ b := by unfold b; omega
  have ab : a ≠ b := by unfold b; omega
  let θ := fun _ : Nat => C
  have base : Holds r θ (replacement p) :=
    unclose (p := replacement p) (n := span (replacement p)) (valid θ)
  let σ := setAt θ a D
  have good : Holds r σ (.all 0 (.imp (.mem 0 a) (uniqueOutput p))) := by
    intro x hx
    have member : r x D := by simpa [σ,Holds,setAt,a0] using hx
    apply outputAt p P test
    simpa [σ,θ,setAt,a2] using fn x member
  have main : Holds r σ (exF b (.all 1
      (iffF (.mem 1 b) (exF 0 (andF (.mem 0 a) p))))) := base D good
  rw [B.holds_exF] at main
  obtain ⟨Y,row⟩ := main
  refine ⟨Y,fun y => ?_⟩
  have f : Holds r (setAt (setAt σ b Y) 1 y)
      (iffF (.mem 1 b) (exF 0 (andF (.mem 0 a) p))) := row y
  simp only [B.holds_iffF,B.holds_exF,B.holds_andF,test] at f
  simpa [σ,θ,Holds,setAt,a0,a1,a2,b1,b2,ab] using f

#print axioms replaceAt
end LTF.TOP2.Branch.Bill
