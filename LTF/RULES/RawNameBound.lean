import LTF.RULES.RawFreeCases

/-! Actual free names are smaller than the internally well-formed
formula that contains them. This supplies fresh internal padding
coordinates without an external syntax restriction. -/
namespace LTF.RULES.RawTree
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.LA2.Checker (WF Absent)
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M] {x c : M}

theorem freeNameSmall (wf : WF c)
    (free : Runs B.Raw.free (pair x c) (num 1)) : lt x c := by
  let P := fun c => WF c → Runs B.Raw.free (pair x c) (num 1) → lt x c
  have dp : Definable P := by
    unfold Definable P
    apply dp_imp
    · unfold WF
      apply app₂ (RawRec.runDef (M := M) B.Raw.wf)
      · apply dt_var
      · apply dt_const
    apply dp_imp
    · apply app₂ (RawRec.runDef (M := M) B.Raw.free)
      · apply dt_pair
        · apply dt_const
        · apply dt_var
      · apply dt_const
    apply dp_lt
    · apply dt_const
    · apply dt_var
  suffices P c from this wf free
  apply strong_induction_on c dp
  intro c ih wf free
  obtain ⟨i,j,kind⟩ := wfCases wf
  rcases kind with rfl | rfl | ⟨rfl,wi⟩ | ⟨rfl,wi,wj⟩ | ⟨rfl,wj⟩
  · rcases freeEqIff.mp free with atLeft | atRight
    · rw [atLeft]
      exact Choice.leftSmall 0 i j
    · rw [atRight]
      exact Choice.rightSmall 0 i j
  · rcases freeMemIff.mp free with atLeft | atRight
    · rw [atLeft]
      exact Choice.leftSmall 1 i j
    · rw [atRight]
      exact Choice.rightSmall 1 i j
  · exact lt_trans (ih i (Choice.negSmall i) wi (freeNegIff.mp free))
      (Choice.negSmall i)
  · rcases freeImpIff.mp free with left | right
    · exact lt_trans (ih i (Choice.leftSmall 3 i j) wi left) (Choice.leftSmall 3 i j)
    · exact lt_trans (ih j (Choice.rightSmall 3 i j) wj right) (Choice.rightSmall 3 i j)
  · exact lt_trans (ih j (Choice.rightSmall 4 i j) wj (freeAllIff.mp free).2)
      (Choice.rightSmall 4 i j)

theorem freshAbove (wf : WF c) (bound : le c x) : Absent x c :=
  absentOfNotFree (fun free => not_lt_of_le bound (freeNameSmall wf free))

theorem freshCode (wf : WF c) : Absent c c :=
  freshAbove wf (le_refl c)

#print axioms freeNameSmall
#print axioms freshCode
end LTF.RULES.RawTree
