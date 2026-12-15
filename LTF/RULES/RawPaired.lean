import LTF.RULES.RawSafe
import LTF.RULES.RawFree
import LTF.RULES.PairedBuild

/-! The original internal WF/Safe/Subst judgments produce the existing
paired traversal certificate; no standard-code restriction is imposed. -/
namespace LTF.RULES.RawTree
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.LA2.Checker (WF Safe Subst)
open LTF.H6.Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M] {x y a d : M}

private theorem indexFixed {i j : M} (ne : i ≠ x)
    (h : Replacement.changeIndex x y i j) : j = i := by
  rcases h with ⟨eq,_⟩ | ⟨_,eq⟩
  · exact (ne eq).elim
  · exact eq

theorem substFixed (wf : WF a) (absent : ¬ Runs B.Raw.free (pair x a) (num 1))
    (sub : Subst x y a d) : d = a := by
  let dw := RawRec.runDef (M := M) B.Raw.wf
  let df := RawRec.runDef (M := M) B.Raw.free
  let ds := RawRec.runDef (M := M) B.Raw.subst
  let P := fun a => ∀ d, WF a → (¬ Runs B.Raw.free (pair x a) (num 1)) →
    Subst x y a d → d = a
  have dp : Definable P := by
    unfold Definable P WF Subst
    repeat' first
      | apply app₂ dw
      | apply app₂ df
      | apply app₂ ds
      | apply dt_pair
      | apply dt_const
      | apply dt_var
      | apply dp_eq
      | apply dp_not
      | apply dp_imp
      | apply dp_all
  suffices P a from this d wf absent sub
  apply strong_induction_on a dp
  intro a ih d wf absent sub
  obtain ⟨i,j,eq | eq | ⟨eq,wi⟩ | ⟨eq,wi,wj⟩ | ⟨eq,wj⟩⟩ := wfCases wf
  · subst a
    obtain ⟨u,v,ri,rj,rfl⟩ := substEq sub
    have ni : i ≠ x := by
      intro e
      subst i
      exact absent (freeEqLeft x j)
    have nj : j ≠ x := by
      intro e
      subst j
      exact absent (freeEqRight x i)
    rw [indexFixed ni ri,indexFixed nj rj]
  · subst a
    obtain ⟨u,v,ri,rj,rfl⟩ := substMem sub
    have ni : i ≠ x := by
      intro e
      subst i
      exact absent (freeMemLeft x j)
    have nj : j ≠ x := by
      intro e
      subst j
      exact absent (freeMemRight x i)
    rw [indexFixed ni ri,indexFixed nj rj]
  · subst a
    obtain ⟨u,su,rfl⟩ := substNeg sub
    have ni : ¬ Runs B.Raw.free (pair x i) (num 1) := fun h => absent (freeNeg h)
    rw [ih i (Choice.negSmall i) u wi ni su]
  · subst a
    obtain ⟨u,v,su,sv,rfl⟩ := substImp sub
    have ni : ¬ Runs B.Raw.free (pair x i) (num 1) := fun h => absent (freeImpLeft h)
    have nj : ¬ Runs B.Raw.free (pair x j) (num 1) := fun h => absent (freeImpRight h)
    rw [ih i (Choice.leftSmall 3 i j) u wi ni su,
      ih j (Choice.rightSmall 3 i j) v wj nj sv]
  · subst a
    rcases substAll sub with ⟨_,rfl⟩ | ⟨ne,u,su,rfl⟩
    · rfl
    · have nj : ¬ Runs B.Raw.free (pair x j) (num 1) := fun h => absent (freeAll ne h)
      rw [ih j (Choice.rightSmall 4 i j) u wj nj su]

private theorem pairedDef (x y : M) : Definable₂ (Norm.Paired x y) := by
  unfold Definable₂ Norm.Paired Norm.Under Replacement.step Replacement.changeIndex
    Diagonal.atom Choice.negCode
  repeat' first
    | apply dp_mark
    | apply dt_pair
    | apply dt_const
    | apply dt_var
    | apply dp_eq
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_ex
    | apply dp_all

/-- Actual internal raw certificates imply the paired traversal relation. -/
theorem paired (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d) :
    Norm.Paired x y a d := by
  let dw := RawRec.runDef (M := M) B.Raw.wf
  let ds := RawRec.runDef (M := M) B.Raw.safe
  let du := RawRec.runDef (M := M) B.Raw.subst
  let dn := pairedDef (M := M) x y
  let P := fun a => ∀ d, WF a → Safe x y a → Subst x y a d → Norm.Paired x y a d
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_imp
    · unfold WF
      apply app₂ dw
      · apply dt_var
      · apply dt_const
    apply dp_imp
    · unfold Safe
      apply app₂ ds
      · apply dt_pair
        · apply dt_const
        · apply dt_pair
          · apply dt_const
          · apply dt_var
      · apply dt_const
    apply dp_imp
    · unfold Subst
      apply app₂ du
      · apply dt_pair
        · apply dt_const
        · apply dt_pair
          · apply dt_const
          · apply dt_var
      · apply dt_var
    apply app₂ dn <;> apply dt_var
  suffices P a from this d wf safe sub
  apply strong_induction_on a dp
  intro a ih d wf safe sub
  obtain ⟨i,j,eq | eq | ⟨eq,wi⟩ | ⟨eq,wi,wj⟩ | ⟨eq,wj⟩⟩ := wfCases wf
  · subst a
    obtain ⟨u,v,ri,rj,rfl⟩ := substEq sub
    exact PairedBuild.equality ri rj
  · subst a
    obtain ⟨u,v,ri,rj,rfl⟩ := substMem sub
    exact PairedBuild.membership ri rj
  · subst a
    obtain ⟨u,su,rfl⟩ := substNeg sub
    exact PairedBuild.negate (ih i (Choice.negSmall i) u wi (safeNeg safe) su)
  · subst a
    obtain ⟨u,v,su,sv,rfl⟩ := substImp sub
    obtain ⟨si,sj⟩ := safeImp safe
    exact PairedBuild.implication
      (ih i (Choice.leftSmall 3 i j) u wi si su)
      (ih j (Choice.rightSmall 3 i j) v wj sj sv)
  · subst a
    rcases substAll sub with ⟨_,rfl⟩ | ⟨ne,u,su,rfl⟩
    · exact PairedBuild.same x y (atom 4 i j)
    · rcases safeAll safe with eq | ⟨_,sj,iy | absent⟩
      · exact (ne eq).elim
      · exact (ih j (Choice.rightSmall 4 i j) u wj sj su).all
          (Ne.symm ne) (Ne.symm iy)
      · rw [substFixed wj absent su]
        exact PairedBuild.same x y (atom 4 i j)

/-- The output code and its normalization graph are both exhibited.
This theorem is about normalized semantics, as in Norm.substAt. -/
theorem normalized {D : M → Prop} {W : Choice.Choices M}
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d) (e : M) :
    ∃ c, Norm.Graph (num 0) e (Norm.substitution x y a d) c ∧
      Free.Positive D W c e := by
  obtain ⟨c,g⟩ := Norm.total e (Norm.substitution x y a d) (num 0)
  exact ⟨c,g,Norm.substAt (paired wf safe sub) g⟩

#print axioms substFixed
#print axioms paired
#print axioms normalized
end LTF.RULES.RawTree
