import LTF.RULES.RawSubst

/-! Structural capture conditions from the actual Raw.safe program. -/
namespace LTF.RULES.RawTree
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open RawRun RawAccess
open LTF.LA2.Checker (Safe)
open LTF.H6.Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M] {x y i j : M}

theorem safeNeg (h : Safe x y (Choice.negCode i)) : Safe x y i := by
  obtain ⟨a,b,u,v,ha,_,ga,_,run⟩ := (safeGraph h).node (negNe i)
  rw [RawRun.unique ha (negLeft i)] at ga
  have rn := frameNode (pair x y) (Choice.negCode i) u v
  have child := mux2 (head rn) run
  rw [RawRun.unique (frameFirst (pair x y) (Choice.negCode i) u v) child] at ga
  exact safeRun ga

theorem safeImp (h : Safe x y (atom 3 i j)) : Safe x y i ∧ Safe x y j := by
  obtain ⟨a,b,u,v,ha,hb,ga,gb,run⟩ := (safeGraph h).node (atomNe 3 i j)
  rw [RawRun.unique ha (atomLeft 3 i j)] at ga
  rw [RawRun.unique hb (atomRight 3 i j)] at gb
  have rn := frameNode (pair x y) (atom 3 i j) u v
  obtain ⟨left,right⟩ := runBoth (mux3 (head rn) run)
  rw [RawRun.unique (frameFirst (pair x y) (atom 3 i j) u v) left] at ga
  rw [RawRun.unique (frameSecond (pair x y) (atom 3 i j) u v) right] at gb
  exact ⟨safeRun ga,safeRun gb⟩

theorem safeAll (h : Safe x y (atom 4 i j)) :
    i = x ∨ (i ≠ x ∧ Safe x y j ∧
      (i ≠ y ∨ ¬ Runs B.Raw.free (pair x j) (num 1))) := by
  obtain ⟨a,b,u,v,_,hb,_,gb,run⟩ := (safeGraph h).node (atomNe 4 i j)
  rw [RawRun.unique hb (atomRight 4 i j)] at gb
  have rn := frameNode (pair x y) (atom 4 i j) u v
  have ri := RawFold.leftFrom rn (atomLeft 4 i j)
  have rj := RawFold.rightFrom rn (atomRight 4 i j)
  have rx := frameX x y (atom 4 i j) u v
  have ry := frameY x y (atom 4 i j) u v
  have rv := frameSecond (pair x y) (atom 4 i j) u v
  rcases branch ri rx (mux4 (head rn) run) with ⟨eq,_⟩ | ⟨ix,rest⟩
  · exact .inl eq
  rcases branch ri ry rest with ⟨_,under⟩ | ⟨iy,child⟩
  · obtain ⟨w,hw⟩ := RawRun.total B.Raw.free (pair x j)
    have query := compose (pack rx rj) hw
    rcases branch query (show Runs (.lit 1) (frame (pair x y) (atom 4 i j) u v)
      (num 1) from rfl) under with ⟨_,no⟩ | ⟨ne,child⟩
    · exact (oneNe (runLit no)).elim
    · rw [RawRun.unique rv child] at gb
      exact .inr ⟨ix,safeRun gb,.inr (fun h => ne (RawRun.unique hw h))⟩
  · rw [RawRun.unique rv child] at gb
    exact .inr ⟨ix,safeRun gb,.inl iy⟩

#print axioms safeNeg
#print axioms safeImp
#print axioms safeAll
end LTF.RULES.RawTree
