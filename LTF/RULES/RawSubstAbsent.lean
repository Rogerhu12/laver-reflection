import LTF.RULES.RawFreeCases

/-! Replacing a distinct free name removes that name from the result.
Both the formation and the free-name checks are the original internal
Raw executions. The capture condition is not needed for this fact. -/
namespace LTF.RULES.RawTree
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.LA2.Checker (WF Subst Absent)
open LTF.H6.Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M] {x y a d : M}

private theorem changedAway {i j : M} (ne : x ≠ y)
    (h : Replacement.changeIndex x y i j) : x ≠ j := by
  rcases h with ⟨_,rfl⟩ | ⟨ne,rfl⟩
  · exact ne
  · exact Ne.symm ne

theorem substAbsent (ne : x ≠ y) (wf : WF a) (sub : Subst x y a d) : Absent x d := by
  let dw := RawRec.runDef (M := M) B.Raw.wf
  let df := RawRec.runDef (M := M) B.Raw.free
  let ds := RawRec.runDef (M := M) B.Raw.subst
  let P := fun a => ∀ d, WF a → Subst x y a d → Absent x d
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_imp
    · unfold WF
      apply app₂ dw
      · apply dt_var
      · apply dt_const
    apply dp_imp
    · unfold Subst
      apply app₂ ds
      · apply dt_pair
        · apply dt_const
        · apply dt_pair
          · apply dt_const
          · apply dt_var
      · apply dt_var
    unfold Absent
    apply app₂ df
    · apply dt_pair
      · apply dt_const
      · apply dt_var
    · apply dt_const
  suffices P a from this d wf sub
  apply strong_induction_on a dp
  intro a ih d wf sub
  obtain ⟨i,j,eq | eq | ⟨eq,wi⟩ | ⟨eq,wi,wj⟩ | ⟨eq,wj⟩⟩ := wfCases wf
  · subst a
    obtain ⟨u,v,ri,rj,rfl⟩ := substEq sub
    exact absentEqIntro (changedAway ne ri) (changedAway ne rj)
  · subst a
    obtain ⟨u,v,ri,rj,rfl⟩ := substMem sub
    exact absentMemIntro (changedAway ne ri) (changedAway ne rj)
  · subst a
    obtain ⟨u,su,rfl⟩ := substNeg sub
    exact absentNegIntro (ih i (Choice.negSmall i) u wi su)
  · subst a
    obtain ⟨u,v,su,sv,rfl⟩ := substImp sub
    exact absentImpIntro (ih i (Choice.leftSmall 3 i j) u wi su)
      (ih j (Choice.rightSmall 3 i j) v wj sv)
  · subst a
    rcases substAll sub with ⟨ix,eq⟩ | ⟨_,u,su,eq⟩
    · rw [eq,ix]
      exact absentAllBound x j
    · rw [eq]
      exact absentAllIntro i (ih j (Choice.rightSmall 4 i j) u wj su)

#print axioms substAbsent
end LTF.RULES.RawTree
