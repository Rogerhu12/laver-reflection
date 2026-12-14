import LTF.RULES.RawFormation
import LTF.RULES.CodeMapCompletion
import LTF.RULES.NormTransport
import LTF.RULES.SubstitutionEnv
import LTF.RULES.LiveExtract
import LTF.RULES.DistCode

/-! Shape and value facts used when Boolean tables are indexed by
normal forms of the actual internally well-formed source codes. -/
namespace LTF.RULES.NormImages
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.H6.Diagonal (atom Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M] {u e a b d : M}

theorem wfDefined : Definable (WF (M := M)) := by
  unfold Definable WF
  apply app₂ (RawRec.runDef (M := M) B.Raw.wf)
  · apply dt_var
  · apply dt_const

private theorem tags {s t : M} (i j : Nat) (ne : i ≠ j) :
    pair (num i) s ≠ pair (num j) t :=
  fun eq => ne (num_inj.mp (pair_inj eq).1)

theorem wfNeg (wf : WF (negCode a)) : WF a := by
  obtain ⟨i,j,kind⟩ := RawTree.wfCases wf
  rcases kind with eq | eq | ⟨eq,hi⟩ | ⟨eq,_,_⟩ | ⟨eq,_⟩
  · exact (tags 2 0 (by decide) eq).elim
  · exact (tags 2 1 (by decide) eq).elim
  · rw [(pair_inj (pair_inj eq).2).1]
    exact hi
  · exact (tags 2 3 (by decide) eq).elim
  · exact (tags 2 4 (by decide) eq).elim

theorem wfImp (wf : WF (atom 3 a b)) : WF a ∧ WF b := by
  obtain ⟨i,j,kind⟩ := RawTree.wfCases wf
  rcases kind with eq | eq | ⟨eq,_⟩ | ⟨eq,hi,hj⟩ | ⟨eq,_⟩
  · exact (tags 3 0 (by decide) eq).elim
  · exact (tags 3 1 (by decide) eq).elim
  · exact (tags 3 2 (by decide) eq).elim
  · have children := pair_inj (pair_inj eq).2
    rw [children.1,(pair_inj children.2).1]
    exact ⟨hi,hj⟩
  · exact (tags 3 4 (by decide) eq).elim

theorem wfAll {i : M} (wf : WF (atom 4 i a)) : WF a := by
  obtain ⟨j,k,kind⟩ := RawTree.wfCases wf
  rcases kind with eq | eq | ⟨eq,_⟩ | ⟨eq,_,_⟩ | ⟨eq,hk⟩
  · exact (tags 4 0 (by decide) eq).elim
  · exact (tags 4 1 (by decide) eq).elim
  · exact (tags 4 2 (by decide) eq).elim
  · exact (tags 4 3 (by decide) eq).elim
  · rw [(pair_inj (pair_inj (pair_inj eq).2).2).1]
    exact hk

theorem leafReflect (wf : WF a) (run : Norm.Graph u e a d) (leaf : Free.Leaf d) :
    Free.Leaf a := by
  obtain ⟨i,j,kind⟩ := RawTree.wfCases wf
  rcases kind with eq | eq | ⟨eq,_⟩ | ⟨eq,_,_⟩ | ⟨eq,_⟩
  · exact ⟨i,j,.inl eq⟩
  · exact ⟨i,j,.inr (.inl eq)⟩
  · subst a
    obtain ⟨c,eq,_⟩ := run.neg
    exact (leaf.notNeg eq).elim
  · subst a
    obtain ⟨c,q,eq,_,_⟩ := run.imp
    exact (leaf.notImp eq).elim
  · exact ⟨i,j,.inr (.inr eq)⟩

theorem aliasReads {i j : M} (h : Aliases.First u e i j) :
    ∀ z, Lookup e i z ↔ Lookup e j z := by
  intro z
  constructor
  · exact Aliases.value h
  · intro right
    obtain ⟨w,left⟩ := Diagonal.existsLookup e i
    rw [Diagonal.unique right (Aliases.value h left)]
    exact left

/-- Normalization preserves the original internal WF checker. -/
theorem formed (wf : WF a) (graph : Norm.Graph u e a d) : WF d := by
  let P := fun a : M => ∀ u e d, WF a → Norm.Graph u e a d → WF d
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · apply app₁ wfDefined <;> apply dt_var
    apply dp_imp
    · apply app₄ Norm.defGraph <;> apply dt_var
    apply app₁ wfDefined <;> apply dt_var
  suffices P a from this u e d wf graph
  apply strong_induction_on a dp
  intro a ih u e d wf graph
  obtain ⟨i,j,kind⟩ := RawTree.wfCases wf
  rcases kind with rfl | rfl | ⟨rfl,wi⟩ | ⟨rfl,wi,wj⟩ | ⟨rfl,wj⟩
  · obtain ⟨k,l,rfl,_,_⟩ := graph.eq
    exact RawTree.wfEqIntro k l
  · obtain ⟨k,l,rfl,_,_⟩ := graph.mem
    exact RawTree.wfMemIntro k l
  · obtain ⟨k,rfl,child⟩ := graph.neg
    exact RawTree.wfNegIntro (ih i (Choice.negSmall i) u e k wi child)
  · obtain ⟨k,l,rfl,left,right⟩ := graph.imp
    exact RawTree.wfImpIntro (ih i (Choice.leftSmall 3 i j) u e k wi left)
      (ih j (Choice.rightSmall 3 i j) u e l wj right)
  · obtain ⟨v,k,rfl,_,child⟩ := graph.all
    exact RawTree.wfAllIntro i (ih j (Choice.rightSmall 4 i j) v e k wj child)

#print axioms formed
#print axioms wfImp
#print axioms leafReflect
#print axioms aliasReads
end LTF.RULES.NormImages
