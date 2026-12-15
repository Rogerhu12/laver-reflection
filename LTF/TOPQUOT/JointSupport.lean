import LTF.TOPQUOT.JointTrace
import LTF.TOPQUOT.Supported
import LTF.TOPJOIN.Common

/-! Keep the logical diagram, all root axiom instances, the moving
segments and the arithmetic observations together through both prefix
selections. The resulting kit is built from the very same predicate
that describes the moving names. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.DESCENT LTF.RULES
open LTF.TOP2.Branch (Traced)
variable {M : Type} [Ops M] [IsPA M] {V F : M → Prop} {D k : M}
  {Q : M → (M → Prop) → (M → Prop) → Prop}

def Ground (k : M) (V : M → Prop) :=
  Trial.Diagram k V ∧ Trial.Request Trial.Source Trial.support k V

theorem groundDef : Definable₂ (fun k u : M => Ground k (bit u)) :=
  dp_and Trial.diagramDef (dp_and (Trial.rootsDef Trial.sourceDef)
    (dp_and Trial.apartDef (Trial.extraDef Trial.support)))

theorem groundKit (d : Definable V) (h : Traced V Ground) :
    ∃ (t : Trial.Truth V) (a : Trial.Atomic V), Nonempty (Kit (ofTrial d t a).raw) := by
  have tr : Traced V Trial.Diagram := h.map (fun _ _ p => p.1)
  have rt : Traced V (Trial.Roots Trial.Source) := h.map (fun _ _ p => p.2.1)
  have ap : Traced V Trial.Apart := h.map (fun _ _ p => p.2.2.1)
  have e : Traced V (Trial.Extra Trial.support) := h.map (fun _ _ p => p.2.2.2)
  have t := Trial.trace (tr.map (fun _ _ p => p.1))
  have a := Trial.atomic tr
  exact ⟨t,a,makeKit d t a (fun _ _ p => Trial.rootsAt rt p)
    (Trial.apartAt ap) (Trial.extraAt e)⟩

def Joint (D : M) (Q : M → (M → Prop) → (M → Prop) → Prop)
    (k : M) (V F : M → Prop) :=
  Ground k V ∧ TOPJOIN.Marks D k V ∧ Q k V F

theorem jointDef (D : M) (d : Definable₃ (fun k u v : M => Q k (bit u) (bit v))) :
    Definable₃ (fun k u v : M => Joint D Q k (bit u) (bit v)) :=
  dp_and (app₂ groundDef (dt_var 0) (dt_var 1))
    (dp_and (app₂ (TOPJOIN.marksDef D) (dt_var 0) (dt_var 1)) d)

theorem jointKit (dQ : Definable₃ (fun k u v : M => Q k (bit u) (bit v)))
    (cofinal : ∀ b, ∃ k u v, lt b k ∧ Joint D Q k (bit u) (bit v)) :
    ∃ (V F : M → Prop) (d : Definable V) (t : Trial.Truth V) (a : Trial.Atomic V),
      Definable F ∧ Nonempty (Kit (ofTrial d t a).raw) ∧
        TOPJOIN.Common D V ∧ Coupled V F Q := by
  obtain ⟨V,F,d,df,h⟩ := Coupled.choose (Q := Joint D Q) (jointDef D dQ) cofinal
  obtain ⟨t,a,L⟩ := groundKit d (h.left (fun _ _ _ p => p.1))
  exact ⟨V,F,d,t,a,df,L,TOPJOIN.common (h.left (fun _ _ _ p => p.2.1)),
    h.map (fun _ _ _ p => p.2.2)⟩

#print axioms groundKit
#print axioms jointKit
end LTF.TOPQUOT
