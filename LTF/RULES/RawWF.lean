import LTF.RULES.RawTree

/-! Formation inversion through the actual Raw.wf execution. -/
namespace LTF.RULES.RawTree
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open RawRun RawAccess
open LTF.LA2.Checker (WF)
open LTF.H6.Diagonal (atom)

variable {M : Type} [Ops M] [IsPA M] {n y : M}

theorem wfGraph (h : WF n) : RawFold.Graph wfFold (num 0) n (num 1) := by
  have run : Runs (B.Raw.A.foldP (.lit 0) B.Raw.A.id wfFold) n (num 1) := by
    rw [← wfLayout]
    exact h
  exact RawFold.Graph.fromRun
    (show Runs (.lit 0) n (num 0) from rfl) (show Runs B.Raw.A.id n n from rfl) run

theorem wfRun (h : RawFold.Graph wfFold (num 0) n y) : Runs B.Raw.wf n y := by
  rw [wfLayout]
  exact RawFold.Graph.toRun
    (show Runs (.lit 0) n (num 0) from rfl) (show Runs B.Raw.A.id n n from rfl) h

theorem wfNe (h : WF n) : n ≠ num 0 := by
  rintro rfl
  exact oneNe (wfGraph h).atZero

def WFView (n : M) :=
  ∃ i j, n = atom 0 i j ∨ n = atom 1 i j ∨
    (n = Choice.negCode i ∧ WF i) ∨ (n = atom 3 i j ∧ WF i ∧ WF j) ∨
    (n = atom 4 i j ∧ WF j)

theorem wfCases (h : WF n) : WFView n := by
  obtain ⟨i,j,u,v,hl,hr,gu,gv,run⟩ := (wfGraph h).node (wfNe h)
  obtain ⟨z,hz,stage⟩ := compIff.mp run
  rw [sndOf hz] at stage
  let e := pair n (pair u v)
  have root : Runs B.Raw.A.id e e := rfl
  have hn : Runs B.Raw.A.id.hd e n := head root
  have hi := RawFold.leftFrom hn hl
  have hj := RawFold.rightFrom hn hr
  have hu : Runs B.Raw.A.id.tl.hd e u := head (tail root)
  have hv : Runs B.Raw.A.id.tl.tl e v := tail (tail root)
  rcases branch hn (two 0 hi hj) stage with ⟨eq,_⟩ | ⟨_,rest⟩
  · exact ⟨i,j,.inl eq⟩
  rcases branch hn (two 1 hi hj) rest with ⟨eq,_⟩ | ⟨_,rest⟩
  · exact ⟨i,j,.inr (.inl eq)⟩
  rcases branch hn (one 2 hi) rest with ⟨eq,child⟩ | ⟨_,rest⟩
  · rw [RawRun.unique hu child] at gu
    exact ⟨i,j,.inr (.inr (.inl ⟨eq,wfRun gu⟩))⟩
  rcases branch hn (two 3 hi hj) rest with ⟨eq,both⟩ | ⟨_,rest⟩
  · obtain ⟨pu,pv⟩ := runBoth both
    rw [RawRun.unique hu pu] at gu
    rw [RawRun.unique hv pv] at gv
    exact ⟨i,j,.inr (.inr (.inr (.inl ⟨eq,wfRun gu,wfRun gv⟩)))⟩
  rcases branch hn (two 4 hi hj) rest with ⟨eq,child⟩ | ⟨_,no⟩
  · rw [RawRun.unique hv child] at gv
    exact ⟨i,j,.inr (.inr (.inr (.inr ⟨eq,wfRun gv⟩)))⟩
  · exact (oneNe (runLit no)).elim

#print axioms wfCases
#print axioms wfNe
end LTF.RULES.RawTree
