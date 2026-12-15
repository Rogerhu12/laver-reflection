import LTF.TOP2.BranchMergePull

/-!
# Exact separation axioms on the quotient

The cut on raw objects is charged to the translation of the matrix.
The resulting axiom on classes uses the original auxiliary variables.
-/
namespace LTF.TOP2.Branch.Merge
open LTF.B (Fm ZAx)
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers
variable {α : Type} {r : α → α → Prop}

private theorem bind {p : Fm} (ok : B.Valid r p) (k : Nat) :
    B.Valid r (bindBelow p k) := by
  induction k with
  | zero => exact ok
  | succ k ih =>
    intro θ
    rw [bindBelow]
    split
    · exact fun x => ih (setAt θ k x)
    exact ih θ

theorem ofSlices {p : Fm}
    (rows : ∀ θ, G.Slice r (fun x => Holds r (setAt θ 0 x) p)) :
    B.Valid r (ZAx.sep p).form := by
  refine bind (p := separation p) ?_ (span (separation p))
  intro θ
  let a := span p + 2
  let b := a + 1
  change ∀ D : α, Holds r (setAt θ a D) (exF b
    (.all 0 (iffF (.mem 0 b) (andF (.mem 0 a) p))))
  intro D
  obtain ⟨F,h⟩ := rows θ D
  rw [B.holds_exF]
  refine ⟨F,?_⟩
  intro x
  let σ := setAt (setAt θ a D) b F
  change Holds r (setAt σ 0 x) (iffF (.mem 0 b) (andF (.mem 0 a) p))
  rw [B.holds_iffF,B.holds_andF]
  have ha : a ≠ 0 := by unfold a; omega
  have hb : b ≠ 0 := by unfold b; omega
  have hab : a ≠ b := by unfold b; omega
  have d : setAt σ 0 x a = D := by simp [σ,setAt,ha,hab]
  have f : setAt σ 0 x b = F := by simp [σ,setAt,hb]
  change r x (setAt σ 0 x b) ↔ r x (setAt σ 0 x a) ∧ Holds r (setAt σ 0 x) p
  rw [d,f]
  refine (h x).trans (and_congr Iff.rfl (B.Fm.holds_congr p ?_))
  intro i hi
  have small : i < span p := by
    apply Nat.lt_of_not_ge
    intro ge
    rw [above ge] at hi
    contradiction
  have ia : i ≠ a := by unfold a; omega
  have ib : i ≠ b := by unfold b a; omega
  simp only [σ,setAt,ite_eq_right ib,ite_eq_right ia]

theorem Base.transfer (L : Base r) {f : Fm} (cut : B.Valid r (ZAx.sep (pull f)).form) :
    B.Valid L.mem (ZAx.sep f).form :=
  ofSlices (L.pulledSlice f cut)

#print axioms Base.transfer
end LTF.TOP2.Branch.Merge
