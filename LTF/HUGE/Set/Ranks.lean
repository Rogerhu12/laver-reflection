import LTF.HUGE.Set.Ordinals

/-! The internal hierarchy and the actual critical orbit, including its last value. -/
namespace LTF.HUGE.Standard.Template
open LaverReflection
open LTF.EXPORT.SchemeCode (read)
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
variable {X : Type} {r : X → X → Prop} {s : Nat → X} {i a b c d e f : T}
variable {x y z u v w : X} {P Q : Prop} {p q : Z}
namespace View

def Hierarchy (r : X → X → Prop) (l V : X) :=
  ∃ D F, G.Next r l D ∧ GraphOn r F D ∧ G.Reads r F l V ∧
    ∀ j A, G.Reads r F j A → ∀ a, r a A ↔
      ∃ t, r t j ∧ ∃ B, G.Reads r F t B ∧ G.Sub r a B

theorem hierarchy (ha : Slot i s a x) (hb : Slot i s b y) :
    View r i s (level a b) (Hierarchy r x y) := by
  unfold level ex₂ all₂ inSet Hierarchy
  apply View.ex
  intro vD
  apply View.ex
  intro vF
  apply View.both
  · exact .next ha.wk.wk Slot.top.wk
  apply View.both
  · exact .graph .top Slot.top.wk
  apply View.both
  · exact .entry .top ha.wk.wk hb.wk.wk
  apply View.all
  intro vI
  apply View.all
  intro vA
  apply View.imp
  · exact .entry Slot.top.wk.wk Slot.top.wk .top
  apply View.all
  intro vX
  apply View.iff
  · exact .mem .top Slot.top.wk
  apply View.ex
  intro vJ
  apply View.both
  · exact .mem .top Slot.top.wk.wk.wk
  apply View.ex
  intro vB
  exact .both (.entry Slot.top.wk.wk.wk.wk.wk Slot.top.wk .top) (.sub Slot.top.wk.wk .top)

theorem stage (ha : Slot i s a x) (hb : Slot i s b y) :
    View r i s (level a b) (G.RankStage r x y) := by
  apply (hierarchy ha hb).changeProp
  constructor
  · rintro ⟨D,F,n,⟨p,g⟩,v,h⟩
    refine ⟨D,F,n,p,g,v,fun j A l t => (h j A l t).trans ?_⟩
    exact ⟨fun ⟨k,m,B,u,s⟩ => ⟨k,B,m,u,s⟩,fun ⟨k,B,m,u,s⟩ => ⟨k,m,B,u,s⟩⟩
  rintro ⟨D,F,n,p,g,v,h⟩
  refine ⟨D,F,n,⟨p,g⟩,v,fun j A l t => (h j A l t).trans ?_⟩
  exact ⟨fun ⟨k,B,m,u,s⟩ => ⟨k,m,B,u,s⟩,fun ⟨k,m,B,u,s⟩ => ⟨k,B,m,u,s⟩⟩

theorem crit (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) :
    View r i s (critical a b c) (Critical r x y z) := by
  unfold critical ex₃ ex₂ onSet Critical
  apply View.ex
  intro vD
  apply View.ex
  intro vU
  apply View.both
  · exact .next hc.wk.wk Slot.top.wk
  apply View.both
  · exact .mapsTo .top Slot.top.wk hb.wk.wk
  apply View.both
  · apply View.ex
    intro vO
    apply View.ex
    intro vA
    apply View.both
    · exact .empty Slot.top.wk
    apply View.both
    · exact .entry Slot.top.wk.wk Slot.top.wk .top
    apply View.both
    · exact .ord .top
    apply View.both
    · exact .neg (.entry ha.wk.wk.wk.wk .top .top)
    apply View.all
    intro vB
    exact .imp (.mem .top Slot.top.wk) (.entry ha.wk.wk.wk.wk.wk .top .top)
  apply View.all
  intro vI
  apply View.imp
  · exact .mem .top hc.wk.wk.wk
  apply View.ex
  intro vJ
  apply View.ex
  intro vX
  apply View.ex
  intro vY
  exact .both (.next Slot.top.wk.wk.wk Slot.top.wk.wk) (.both (.entry Slot.top.wk.wk.wk.wk Slot.top.wk.wk.wk Slot.top.wk) (.both (.entry Slot.top.wk.wk.wk.wk Slot.top.wk.wk .top) (.entry ha.wk.wk.wk.wk.wk.wk Slot.top.wk .top)))

#print axioms stage
#print axioms crit
end View
end LTF.HUGE.Standard.Template
