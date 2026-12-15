import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseSquareTransport
import LTF.CHOICE.CollapseOmegaRegular

/-! A strengthened induction statement for arbitrary infinite
ordinals. At a successor the same lower limit still suffices. -/
namespace LTF.CHOICE.Collapse.Hartogs
open LTF.G
variable {X : Type} {r : X → X → Prop} {a b c d f g i j W x y K u : X}

def Compressed (r : X → X → Prop) (b : X) :=
  ∃ u f, Limit r u ∧ Sub r u b ∧ Square r u ∧ Injects r f b u

theorem limitPure {Γ : Type} [Scope X Γ] {v : Γ → X} (h : SlotVar id v) :
    TypedPure r id (fun z => Limit r (v z)) := by
  unfold Limit EmptyAt
  apply TypedPure.both (Base.ordinalPure h)
  apply TypedPure.both
  · apply TypedPure.neg
    apply TypedPure.all
    exact .neg (.mem .top (.wk h))
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk h))
  apply TypedPure.ex
  exact .both (.mem .top (.wk (.wk h))) (.mem (.wk .top) .top)

theorem squarePure {Γ : Type} [Scope X Γ] {v : Γ → X} (h : SlotVar id v) :
    TypedPure r id (fun z => Square r (v z)) := by
  unfold Square Product
  apply TypedPure.ex
  apply TypedPure.ex
  refine TypedPure.both ?_ (injectsPure .top (.wk .top) (.wk (.wk h)))
  apply TypedPure.all
  apply TypedPure.iff' (.mem .top (.wk (.wk .top)))
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (.mem (.wk .top) (.wk (.wk (.wk (.wk (.wk h))))))
    (.both (.mem .top (.wk (.wk (.wk (.wk (.wk h))))))
      (TypedPure.op (.wk .top) .top (.wk (.wk .top))))

theorem compressedPure {Γ : Type} [Scope X Γ] {v : Γ → X} (h : SlotVar id v) :
    TypedPure r id (fun z => Compressed r (v z)) := by
  unfold Compressed
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (limitPure (.wk .top))
    (.both (Base.subPure (.wk .top) (.wk (.wk h)))
      (.both (squarePure (.wk .top)) (injectsPure .top (.wk (.wk h)) (.wk .top))))

theorem Compressed.square (h : Compressed r b) (S : Sets r) : Square r b := by
  obtain ⟨_,_,_,s,k,e⟩ := h
  exact k.transport S s e

theorem Compressed.step (h : Compressed r b) (B : Base r) : Compressed r (B.succ b) := by
  obtain ⟨u,f,lim,s,k,e⟩ := h
  obtain ⟨g,l⟩ := extend B lim e
  exact ⟨u,g,lim,fun i m => (B.next b i).mpr (.inl (s i m)),k,l⟩

#print axioms Compressed.step
end LTF.CHOICE.Collapse.Hartogs
