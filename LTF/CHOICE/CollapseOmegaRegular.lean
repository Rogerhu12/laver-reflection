import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseOmegaLimit

/-! Bound one fixed graph on an internal finite interval. Induction
does not select a simultaneous sequence of bounds. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {w t n : X}
  (B : Base r) (ind : InductiveSet r t)
  (h : ∀ x, r x w ↔ Arithmetic.Natural r x)

private theorem raiseBound (lim : Limit r w) {a b : X} (m : r a w) (e : r b w) :
    ∃ c, r c w ∧ r a c ∧ r b c := by
  rcases lim.1.2.2 a b m e with l|l|l
  · subst b
    obtain ⟨c,k,v⟩ := lim.2.2 a m
    exact ⟨c,k,v,v⟩
  · obtain ⟨c,k,v⟩ := lim.2.2 b e
    exact ⟨c,k,lim.1.2.1 c k b v a l,v⟩
  obtain ⟨c,k,v⟩ := lim.2.2 a m
  exact ⟨c,k,v,lim.1.2.1 c k a v b l⟩

include B ind h

theorem omegaRegular : Regular r w := by
  have lim := omegaLimit B ind h
  refine ⟨lim,?_⟩
  intro a ma f m
  let Q := fun j => ∃ b, r b w ∧ ∀ i y, r i j → Reads r f i y → r y b
  have dp : TypedPure r id Q := by
    unfold Q
    apply TypedPure.ex
    apply TypedPure.both (.mem .top (.param w))
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (.mem (.wk .top) (.wk (.wk (.wk .root))))
      (.imp (TypedPure.reads (.param f) (.wk .top) .top) (.mem .top (.wk (.wk .top))))
  suffices Q a by
    obtain ⟨b,mb,q⟩ := this
    exact ⟨b,mb,fun i y t => q i y (inDomain m t) t⟩
  refine Arithmetic.natInduct B ind dp (fun _ e => ⟨a,ma,fun i _ l => (e i l).elim⟩)
    ?_ ((h a).mp ma)
  rintro j _ ⟨b,mb,q⟩ k nextJ
  by_cases hit : ∃ y, Reads r f j y
  · obtain ⟨y,t⟩ := hit
    obtain ⟨c,mc,l,v⟩ := raiseBound lim mb (m.2.2 j y t)
    refine ⟨c,mc,?_⟩
    intro i x mi u
    rcases (nextJ i).mp mi with s|rfl
    · exact lim.1.2.1 c mc b l x (q i x s u)
    exact single m t u ▸ v
  refine ⟨b,mb,?_⟩
  intro i x mi u
  rcases (nextJ i).mp mi with s|rfl
  · exact q i x s u
  exact (hit ⟨x,u⟩).elim

theorem omegaReady : Regular r w ∧ BelowDC r w :=
  ⟨omegaRegular B ind h,omegaDC B ind h⟩

#print axioms omegaReady
end LTF.CHOICE.Collapse
