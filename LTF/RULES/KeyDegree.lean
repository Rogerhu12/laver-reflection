import LTF.RULES.KeyMeasure
import LTF.RULES.RawPaired

/-! The actual structural degree used to filter binder supports.
Its graph is total on internal codes; genuine safe substitution
preserves it, while a well-formed universal body has smaller degree. -/
namespace LTF.RULES.KeyDegree
open LTF.A.Model LTF.H6
open Diagonal (atom)
open LTF.LA2.Checker (WF Safe Subst)
variable {M : Type} [Ops M] [IsPA M]
variable {a b d i x y r s : M}

def Degree (a r : M) := Norm.Graph (num 0) (num 0) a r

theorem defined : Definable₂ (Degree (M := M)) := by
  unfold Definable₂ Degree
  apply app₄ Norm.defGraph
  · apply dt_const
  · apply dt_const
  · apply dt_var
  · apply dt_var

theorem total (a : M) : ∃ r, Degree a r :=
  Norm.total (num 0) a (num 0)

theorem unique (left : Degree a r) (right : Degree a s) : r = s :=
  Norm.unique left right

theorem nonincrease (wf : WF a) (graph : Degree a r) : le r a :=
  Key.normNonincrease wf graph

theorem negative (graph : Degree (Choice.negCode a) r) :
    ∃ s, Degree a s ∧ lt s r := by
  obtain ⟨s,rfl,child⟩ := Norm.Graph.neg graph
  exact ⟨s,child,Choice.negSmall s⟩

theorem implication (graph : Degree (atom 3 a b) r) :
    ∃ s t, Degree a s ∧ Degree b t ∧ lt s r ∧ lt t r := by
  obtain ⟨s,t,rfl,left,right⟩ := Norm.Graph.imp graph
  exact ⟨s,t,left,right,Choice.leftSmall 3 s t,Choice.rightSmall 3 s t⟩

theorem forallBody (wf : WF a) (outer : Degree (atom 4 i a) r)
    (inner : Degree a s) : lt s r :=
  Key.bodySmaller wf outer inner

theorem substitution (wf : WF a) (safe : Safe x y a)
    (sub : Subst x y a d) (left : Degree a r) (right : Degree d s) : r = s :=
  Norm.coincide (RawTree.paired wf safe sub)
    ⟨num 1,Assignment.nilValue x,Assignment.nilValue y⟩ left right

theorem substitutedBelow (wf : WF a) (safe : Safe x y a)
    (sub : Subst x y a d)
    (outer : Degree (atom 4 x a) r) (result : Degree d s) : lt s r := by
  obtain ⟨t,body⟩ := total a
  have same := substitution wf safe sub body result
  rw [← same]
  exact forallBody wf outer body

#print axioms total
#print axioms forallBody
#print axioms substitution
#print axioms substitutedBelow
end LTF.RULES.KeyDegree
