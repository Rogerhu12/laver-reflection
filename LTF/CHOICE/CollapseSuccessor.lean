import LTF.CHOICE.CollapseSquare

/-! The successor cardinal of a limit of regulars, computed in
the model itself. No choice principle enters its construction. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {b c d : X}

theorem successor (B : Base r) (lim : Limit r b)
    (reg : ∀ a, r a b → ∃ u, (r u b ∨ u = b) ∧ r a u ∧ Regular r u) :
    ∃ d, Successor r b d := by
  obtain ⟨d,l,m,e,k⟩ := Hartogs.limit B lim
  exact ⟨d,l,m,k,e,Hartogs.square B lim reg⟩

theorem Successor.unique (h : Successor r b c) (B : Base r) (k : Successor r b d) :
    c = d := by
  rcases B.compareOrd h.limit.1 k.limit.1 with e|l|l
  · exact e
  · exact (h.strict (k.lower _ l)).elim
  exact (k.strict (h.lower _ l)).elim

#print axioms successor
#print axioms Successor.unique
end LTF.CHOICE.Collapse
