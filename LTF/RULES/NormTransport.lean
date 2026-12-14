import LTF.RULES.RawWF
import LTF.H6.SubstLogic

/-! Normalization after an environment change respects every old alias
that remains allowed. The conclusion compares the new normalizations;
it does not identify normal forms computed at different assignments. -/
namespace LTF.RULES.NormTransport
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (atom)
open LTF.H6.Aliases (Allowed First Adds)
open LTF.H6.Norm (Graph EqualScope)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]

def Refines (u e v f : M) :=
  ∀ i j, Allowed u e i j → Allowed v f i j

theorem Refines.more {u e v f i p q : M}
    (h : Refines u e v f) (a : Adds u i p) (b : Adds v i q) : Refines p e q f := by
  intro j k old
  rcases old with eq | ⟨pj,pk,s,hj,hk⟩
  · exact .inl eq
  have uj : ¬ bit u j := fun z => pj ((a j).mpr (.inl z))
  have uk : ¬ bit u k := fun z => pk ((a k).mpr (.inl z))
  have ji : j ≠ i := fun z => pj ((a j).mpr (.inr z))
  have ki : k ≠ i := fun z => pk ((a k).mpr (.inr z))
  rcases h j k (.inr ⟨uj,uk,s,hj,hk⟩) with eq | ⟨vj,vk,t,gj,gk⟩
  · exact .inl eq
  · exact .inr ⟨fun z => ((b j).mp z).elim vj ji,
      fun z => ((b k).mp z).elim vk ki,t,gj,gk⟩

private theorem refinesDef : Definable₄ (Refines (M := M)) := by
  unfold Definable₄ Refines Allowed Aliases.Same
  repeat' first
    | apply Assignment.dpLookup
    | apply dp_bit
    | apply dt_const
    | apply dt_var
    | apply dp_eq
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

variable {u v w e f a d c r : M}

/-- A normalization graph is stable under a refinement of its alias
relation, including all protected names under internal binders. -/
theorem stable (wf : WF a) (relation : Refines u e v f) (scope : EqualScope v w)
    (old : Graph u e a d) (left : Graph v f a c) (right : Graph w f d r) : c = r := by
  let dw := RawRec.runDef (M := M) B.Raw.wf
  let P := fun a => ∀ u v w d c r, WF a → Refines u e v f → EqualScope v w →
    Graph u e a d → Graph v f a c → Graph w f d r → c = r
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · unfold WF
      apply app₂ dw
      · apply dt_var
      · apply dt_const
    apply dp_imp
    · apply app₄ refinesDef <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · unfold EqualScope
      apply dp_all
      apply dp_iff <;> apply dp_bit <;> apply dt_var
    apply dp_imp
    · apply app₄ Norm.defGraph <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · apply app₄ Norm.defGraph <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · apply app₄ Norm.defGraph <;> first | apply dt_var | apply dt_const
    apply dp_eq <;> apply dt_var
  suffices P a from this u v w d c r wf relation scope old left right
  apply strong_induction_on a dp
  intro a ih u v w d c r wf relation scope old left right
  obtain ⟨i,j,eq | eq | ⟨eq,wi⟩ | ⟨eq,wi,wj⟩ | ⟨eq,wj⟩⟩ := RawTree.wfCases wf
  · subst a
    obtain ⟨k,l,rfl,hi,hj⟩ := old.eq
    obtain ⟨m,n,rfl,gi,gj⟩ := left.eq
    obtain ⟨s,t,rfl,pi,pj⟩ := right.eq
    rw [Aliases.coincide (relation i k hi.1) gi (scope.move pi),
      Aliases.coincide (relation j l hj.1) gj (scope.move pj)]
  · subst a
    obtain ⟨k,l,rfl,hi,hj⟩ := old.mem
    obtain ⟨m,n,rfl,gi,gj⟩ := left.mem
    obtain ⟨s,t,rfl,pi,pj⟩ := right.mem
    rw [Aliases.coincide (relation i k hi.1) gi (scope.move pi),
      Aliases.coincide (relation j l hj.1) gj (scope.move pj)]
  · subst a
    obtain ⟨k,rfl,h⟩ := old.neg
    obtain ⟨m,rfl,g⟩ := left.neg
    obtain ⟨n,rfl,p⟩ := right.neg
    rw [ih i (Choice.negSmall i) u v w k m n wi relation scope h g p]
  · subst a
    obtain ⟨k,l,rfl,hi,hj⟩ := old.imp
    obtain ⟨m,n,rfl,gi,gj⟩ := left.imp
    obtain ⟨s,t,rfl,pi,pj⟩ := right.imp
    rw [ih i (Choice.leftSmall 3 i j) u v w k m s wi relation scope hi gi pi,
      ih j (Choice.rightSmall 3 i j) u v w l n t wj relation scope hj gj pj]
  · subst a
    obtain ⟨u',l,rfl,hu,hj⟩ := old.all
    obtain ⟨v',n,rfl,hv,gj⟩ := left.all
    obtain ⟨w',t,rfl,hw,pj⟩ := right.all
    rw [ih j (Choice.rightSmall 4 i j) u' v' w' l n t wj
      (relation.more hu hv) (scope.more hv hw) hj gj pj]

/-- Renormalizing the output at the same scope and assignment fixes it. -/
theorem idempotent (wf : WF a) (g : Graph u e a d) : Graph u e d d := by
  obtain ⟨q,hq⟩ := Norm.total e d u
  have eq : d = q := stable wf (fun _ _ h => h) (fun _ => Iff.rfl) g g hq
  rwa [← eq] at hq

/-- A protected binder may be evaluated by an actual assignment update.
The old body and its protected normal form then have equal new normal
forms, although their old and new normal forms need not be identical. -/
theorem underBinder {i z p : M} (wf : WF a) (guard : Adds u i p)
    (update : Assignment.Change e i z f)
    (old : Graph p e a d) (left : Graph u f a c) (right : Graph u f d r) : c = r :=
  stable wf (fun _ _ h => Aliases.through guard update h)
    (fun _ => Iff.rfl) old left right

#print axioms stable
#print axioms idempotent
#print axioms underBinder
end LTF.RULES.NormTransport
