import LTF.HUGE.Set.Elementary
import LTF.HUGE.Set.Ranks

/-! Connect the reified Challenge body to internal elementarity with its own omega and critical sequence. -/
namespace LTF.HUGE.Standard.Template
open LaverReflection
open LTF.EXPORT.SchemeCode (read)
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
variable {X : Type} {r : X → X → Prop} {s : Nat → X} {i a b c d e f : T}
variable {x y z u v w : X} {P Q : Prop} {p q : Z}
namespace View

def RawEmbedding (r : X → X → Prop) (n : X) :=
  B.ArithGraph.InOmega r n ∧ ∃ w l m, (∀ i, r i w ↔ B.ArithGraph.InOmega r i) ∧
    G.Limit r l ∧ G.Limit r m ∧ r w l ∧ r l m ∧ ∃ V W e,
    G.RankStage r l V ∧ G.RankStage r m W ∧ Elementary r e V W ∧ Critical r e l n

theorem embed (Z : ZFC r) (ha : Slot i s a x) :
    View r i s (embedding a) (RawEmbedding r x) := by
  unfold embedding ex₃ ex₂ RawEmbedding
  apply View.both
  · exact .natural Z ha
  apply View.ex
  intro vW
  apply View.ex
  intro vL
  apply View.ex
  intro vR
  apply View.both
  · exact .omegaSet Z Slot.top.wk.wk
  apply View.both
  · exact .lim Slot.top.wk
  apply View.both
  · exact .lim .top
  apply View.both
  · exact .mem Slot.top.wk.wk Slot.top.wk
  apply View.both
  · exact .mem Slot.top.wk .top
  apply View.ex
  intro vV
  apply View.ex
  intro vB
  apply View.ex
  intro vE
  exact .both (.stage Slot.top.wk.wk.wk.wk Slot.top.wk.wk) (.both (.stage Slot.top.wk.wk.wk Slot.top.wk) (.both (.elem Z .top Slot.top.wk.wk Slot.top.wk) (.crit .top Slot.top.wk.wk.wk.wk ha.wk.wk.wk.wk.wk.wk)))

theorem semantic : RawEmbedding r x ↔ HasEmbedding r x := by
  constructor
  · rintro ⟨n,w,l,m,k,f,g,p,q,V,W,e,t,u,h,c⟩
    exact ⟨n,w,l,m,k,f,g,p,q,V,W,e,t,u,(elem_iff k).mp h,c⟩
  rintro ⟨n,w,l,m,k,f,g,p,q,V,W,e,t,u,h,c⟩
  exact ⟨n,w,l,m,k,f,g,p,q,V,W,e,t,u,(elem_iff k).mpr h,c⟩

#print axioms embed
end View
end LTF.HUGE.Standard.Template

namespace LTF.HUGE.Standard.ZFC
open LaverReflection (N)
open EXPORT.SchemeCode.Reify (embeddingFormula)
variable {X : Type} {r : X → X → Prop}

theorem embedding (Z : ZFC r) (n : X) : EmbeddingAt r n ↔ HasEmbedding r n := by
  have h : Template.Slot (N 1) (fun _ => n) (N 0) n := ⟨Nat.lt_succ_self 0,rfl⟩
  exact ((Template.View.embed Z h).atForm (embeddingFormula (N 1)).property).trans
    Template.View.semantic

#print axioms embedding
end LTF.HUGE.Standard.ZFC
