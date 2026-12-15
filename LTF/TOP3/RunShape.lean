import LTF.TOP3.RunStack
import LTF.LA2.Checker

/-! Read the well-formedness fold inside PA. The node check
reconstructs the entire tuple, including its terminator. -/
namespace LTF.TOP3.Run
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.B LTF.LA2.Checker
open Classical
variable {M : Type} [Ops M] [IsPA M] {x y i j a b c z : M}

private def treeL (n : Raw.A) := n.tl.hd
private def treeR (n : Raw.A) := n.tl.tl.hd
private def ok : Raw.A := Raw.A.lit 1
private def no : Raw.A := Raw.A.lit 0
private def both (p q : Raw.A) := Raw.A.ite p ok q no

private def wfStep : Raw.A :=
  let n := Raw.A.id.hd
  let a := treeL n
  let b := treeR n
  let p := Raw.A.id.tl.hd
  let q := Raw.A.id.tl.tl
  Raw.A.ite n (Raw.A.tag 0 [a,b]) ok
    (Raw.A.ite n (Raw.A.tag 1 [a,b]) ok
      (Raw.A.ite n (Raw.A.tag 2 [a]) p
        (Raw.A.ite n (Raw.A.tag 3 [a,b]) (both p q)
          (Raw.A.ite n (Raw.A.tag 4 [a,b]) q no))))

private theorem wfTree (a : M) :
    eval Raw.wf a = tree (wfStep.comp Raw.A.id.tl) (num 0) a := by
  change eval (Raw.A.fold Raw.A.id wfStep) a = _
  unfold Raw.A.fold
  rw [atFoldP,atLit,atId]

private theorem wfStepAt (n l r : M) :
    eval (wfStep.comp Raw.A.id.tl) (pair (num 0) (pair n (pair l r))) =
      if n = equal (left n) (right n) then num 1
      else if n = H.pack 1 [left n,right n] then num 1
      else if n = opposite (left n) then l
      else if n = arrow (left n) (right n) then (if l = num 1 then r else num 0)
      else if n = quant (left n) (right n) then r else num 0 := by
  simp only [wfStep,treeL,treeR,ok,no,both,atComp,atIf,atHd,atTl,atId,atPair,
    atLit,Raw.A.tag,Raw.A.list,hdPair,tlPair] <;> rfl

inductive Shape : M → Prop where
  | eq (i j : M) : Shape (equal i j)
  | mem (i j : M) : Shape (H.pack 1 [i,j])
  | neg (a : M) : WF a → Shape (opposite a)
  | imp (a b : M) : WF a → WF b → Shape (arrow a b)
  | all (i a : M) : WF a → Shape (quant i a)

theorem shape (h : WF a) : Shape a := by
  have e := value h
  rw [wfTree,treeStep _ _ (wfNonzero h),wfStepAt,← wfTree,← wfTree] at e
  split at e
  · rename_i m
    rw [m]
    exact .eq _ _
  split at e
  · rename_i m
    rw [m]
    exact .mem _ _
  split at e
  · rename_i m
    rw [m]
    exact .neg _ ((result ..).mpr e)
  split at e
  · rename_i m
    split at e
    · rename_i p
      rw [m]
      exact .imp _ _ ((result ..).mpr p) ((result ..).mpr e)
    · exact (oneNe e.symm).elim
  split at e
  · rename_i m
    rw [m]
    exact .all _ _ ((result ..).mpr e)
  · exact (oneNe e.symm).elim

#print axioms shape
end LTF.TOP3.Run
