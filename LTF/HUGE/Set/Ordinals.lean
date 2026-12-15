import LTF.HUGE.Set.Graph

/-! Read the ordinal and omega tests, including the distinction
between an inductive set and the least such set. -/
namespace LTF.HUGE.Standard.Template
open LaverReflection
open LTF.EXPORT.SchemeCode (read)
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
variable {X : Type} {r : X → X → Prop} {s : Nat → X} {i a b c d e f : T}
variable {x y z u v w : X} {P Q : Prop} {p q : Z}
namespace View

theorem ind (h : Slot i s a x) :
    View r i s (inductiveSet a) (G.InductiveSet r x) := by
  unfold inductiveSet inSet onSet G.InductiveSet
  apply View.both
  · apply View.ex
    intro vX
    exact .both (.mem .top h.wk) (.empty .top)
  apply View.all
  intro vX
  apply View.imp
  · exact .mem .top h.wk
  apply View.ex
  intro vY
  exact .both (.mem .top h.wk.wk) (.next Slot.top.wk .top)

theorem natural (Z : ZFC r) (h : Slot i s a x) :
    View r i s (natZ a) (B.ArithGraph.InOmega r x) := by
  rw [← Z.natural]
  unfold natZ CHOICE.Arithmetic.Natural
  apply View.all
  intro vX
  exact .imp (.ind .top) (.mem h.wk .top)

theorem omegaSet (Z : ZFC r) (h : Slot i s a x) :
    View r i s (omegaZ a) (∀ y, r y x ↔ B.ArithGraph.InOmega r y) := by
  unfold omegaZ
  apply View.all
  intro vX
  exact .iff (.mem .top h.wk) (.natural Z .top)

theorem trans (h : Slot i s a x) :
    View r i s (transZ a) (G.Closed r x) := by
  unfold transZ onSet G.Closed
  apply View.all
  intro vX
  exact .imp (.mem .top h.wk) (.sub .top h.wk)

def RawOrd (r : X → X → Prop) (x : X) :=
  G.Closed r x ∧ (∀ y, r y x → G.Closed r y) ∧
  ∀ y, r y x → ∀ z, r z x → r y z ∨ y = z ∨ r z y

theorem rawOrd (h : Slot i s a x) :
    View r i s (ordinal a) (RawOrd r x) := by
  unfold ordinal onSet RawOrd
  apply View.both
  · exact .trans h
  apply View.both
  · apply View.all
    intro vX
    exact .imp (.mem .top h.wk) (.trans .top)
  apply View.all
  intro vX
  apply View.imp
  · exact .mem .top h.wk
  apply View.all
  intro vY
  exact .imp (.mem .top h.wk.wk) (.either (.mem Slot.top.wk .top) (.either (.eq Slot.top.wk .top) (.mem .top Slot.top.wk)))

theorem ord (h : Slot i s a x) :
    View r i s (ordinal a) (G.Ordinal r x) := by
  apply (rawOrd h).changeProp
  constructor
  · rintro ⟨m,n,l⟩
    refine ⟨m,n,fun y z hy hz => ?_⟩
    exact or_left_comm.mp (l y hy z hz)
  rintro ⟨m,n,l⟩
  exact ⟨m,n,fun y hy z hz => or_left_comm.mp (l y z hy hz)⟩

theorem lim (h : Slot i s a x) :
    View r i s (limitZ a) (G.Limit r x) := by
  unfold limitZ onSet inSet G.Limit
  apply View.both
  · exact .ord h
  apply View.both
  · exact .neg (.empty h)
  apply View.all
  intro vX
  apply View.imp
  · exact .mem .top h.wk
  apply View.ex
  intro vY
  exact .both (.mem .top h.wk.wk) (.mem Slot.top.wk .top)

#print axioms lim
#print axioms omegaSet
end View
end LTF.HUGE.Standard.Template
