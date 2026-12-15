import LTF.HUGE.Set.Atoms

/-! Every table member must be a pair. Assignment changes and all five recursion clauses use that table. -/
namespace LTF.HUGE.Standard.Template
open LaverReflection
open LTF.EXPORT.SchemeCode (read)
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
variable {X : Type} {r : X → X → Prop} {s : Nat → X} {i a b c d e f : T}
variable {x y z u v w : X} {P Q : Prop} {p q : Z}
namespace View

def RawTable (r : X → X → Prop) (n V F S : X) :=
  (∀ u, r u S → ∃ p, r p F ∧ ∃ t, H6.FiniteGraph.Maps r t n V ∧ G.OP r p t u) ∧
    ∀ t, H6.FiniteGraph.Maps r t n V → TOP2.RulesAt r n V F S t

theorem rawTable (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z) (hd : Slot i s d u) :
    View r i s (satisfaction a b c d) (RawTable r x y z u) := by
  unfold satisfaction onSet inSet all₃ all₂ RawTable TOP2.RulesAt TOP2.AllValue
  apply View.both
  · apply View.all
    intro vU
    apply View.imp
    · exact .mem .top hd.wk
    apply View.ex
    intro vP
    apply View.both
    · exact .mem .top hc.wk.wk
    apply View.ex
    intro vSx
    exact .both (.finiteMaps .top ha.wk.wk.wk hb.wk.wk.wk) (.op Slot.top.wk.wk Slot.top.wk .top)
  apply View.all
  intro vSx
  apply View.imp
  · exact .finiteMaps .top ha.wk hb.wk
  apply View.both
  · exact .atom0 ha.wk hd.wk .top
  apply View.both
  · exact .atom1 ha.wk hd.wk .top
  apply View.both
  · apply View.all
    intro vA
    apply View.all
    intro vP
    exact .imp (.both (.mem Slot.top.wk hc.wk.wk.wk) (.un 2 .top Slot.top.wk)) (.iff (.entry hd.wk.wk.wk .top Slot.top.wk.wk) (.neg (.entry hd.wk.wk.wk Slot.top.wk Slot.top.wk.wk)))
  apply View.both
  · apply View.all
    intro vA
    apply View.all
    intro vB
    apply View.all
    intro vP
    exact .imp (.both (.mem Slot.top.wk.wk hc.wk.wk.wk.wk) (.both (.mem Slot.top.wk hc.wk.wk.wk.wk) (.bin 3 .top Slot.top.wk.wk Slot.top.wk))) (.iff (.entry hd.wk.wk.wk.wk .top Slot.top.wk.wk.wk) (.imp (.entry hd.wk.wk.wk.wk Slot.top.wk.wk Slot.top.wk.wk.wk) (.entry hd.wk.wk.wk.wk Slot.top.wk Slot.top.wk.wk.wk)))
  apply View.all
  intro vI
  apply View.all
  intro vA
  apply View.all
  intro vP
  apply View.imp
  · exact .both (.mem Slot.top.wk.wk ha.wk.wk.wk.wk) (.both (.mem Slot.top.wk hc.wk.wk.wk.wk) (.bin 4 .top Slot.top.wk.wk Slot.top.wk))
  apply View.iff
  · exact .entry hd.wk.wk.wk.wk .top Slot.top.wk.wk.wk
  apply View.all
  intro vU
  exact .imp (.both (.finiteMaps .top ha.wk.wk.wk.wk.wk hb.wk.wk.wk.wk.wk) (.agree Slot.top.wk.wk.wk Slot.top.wk.wk.wk.wk .top)) (.entry hd.wk.wk.wk.wk.wk Slot.top.wk.wk .top)

theorem satLang (ha : Slot i s a x) (hb : Slot i s b y) (hc : Slot i s c z)
    (hd : Slot i s d u) : View r i s (satisfaction a b c d) (TOP2.FullTable r x y z u) := by
  apply (rawTable ha hb hc hd).changeProp
  constructor
  · rintro ⟨h,g⟩
    refine ⟨?_,g⟩
    intro w hw
    obtain ⟨t,m,j,f,v⟩ := h w hw
    exact ⟨t,j,m,f,v⟩
  rintro ⟨h,g⟩
  refine ⟨?_,g⟩
  intro w hw
  obtain ⟨t,j,m,f,v⟩ := h w hw
  exact ⟨t,m,j,f,v⟩

#print axioms satLang
end View
end LTF.HUGE.Standard.Template
