import LTF.CHOICE.Scope
import LTF.CHOICE.LiftWindowEnd

/-! A regular ordinal cannot have an unbounded image of a set
whose ordinal images are already bounded below an earlier limit.
This is a ZF argument using the order on the image itself. -/
namespace LTF.CHOICE.Lift
open LTF.G Collapse
variable {X : Type} {r : X → X → Prop} {a b d f g x y K κ γ : X}

theorem ordinalWell (S : Sets r) (ord : Ordinal r d) : ∃ W, WellOrdered r d W := by
  have dp : Formula r r := fun hx hy => .mem hx hy
  obtain ⟨W,_,k⟩ := S.pack dp d d
  refine ⟨W,?_,?_⟩
  · intro x y mx my
    rcases ord.2.2 x y mx my with e|e|e
    · exact .inl e
    · exact .inr (.inl ((k _ _).mpr ⟨mx,my,e⟩))
    exact .inr (.inr ((k _ _).mpr ⟨my,mx,e⟩))
  intro t _ ne
  obtain ⟨v,h,l⟩ := S.foundation t ne
  exact ⟨v,h,fun y my e => l y ((k _ _).mp e).2.2 my⟩

theorem unbounded (lim : Limit r d) (m : MapsTo r f K d)
    (n : ¬ ∃ b, r b d ∧ ∀ i x, Reads r f i x → r x b) : Cofinal r f K d := by
  refine ⟨m,?_⟩
  intro i mi
  apply Classical.byContradiction
  intro miss
  obtain ⟨j,mj,l⟩ := lim.2.2 i mi
  apply n
  refine ⟨j,mj,?_⟩
  intro k x e
  rcases lim.1.2.2 x i (m.2.2 k x e) mi with eq|sm|big
  · exact eq.symm ▸ l
  · exact lim.1.2.1 j mj i l x sm
  exact (miss ⟨k,x,e,big⟩).elim

theorem rangeSequence (S : Sets r) (reg : Regular r d) (lo : r a d)
    (co : Cofinal r f K d) :
    ∃ g, Injects r g a d ∧ ∀ i x, Reads r g i x → ∃ k, Reads r f k x := by
  let U := fun t x => (∃ k, Reads r f k x) ∧ ∀ j y, Reads r t j y → r y x
  have dp : Formula r U := by
    intro Γ instScope t x ht hx
    unfold U
    apply TypedPure.both
    · apply TypedPure.ex
      exact TypedPure.reads (.param f) .top (.wk hx)
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (TypedPure.reads (.wk (.wk ht)) (.wk .top) .top) (.mem .top (.wk (.wk hx)))
  have serial : Serial r a d U := by
    intro i mi t h
    obtain ⟨b,mb,k⟩ := reg.bound i (reg.limit.1.1 _ lo _ mi) t h
    obtain ⟨j,x,e,l⟩ := co.2 b mb
    exact ⟨x,co.1.2.2 j x e,⟨j,e⟩,fun n y w =>
      reg.limit.1.2.1 x (co.1.2.2 j x e) b l y (k n y w)⟩
  obtain ⟨_,o⟩ := ordinalWell S reg.limit.1
  have ord := reg.limit.1.down lo
  obtain ⟨g,m,h⟩ := o.solve S ord dp serial
  refine ⟨g,⟨m,?_⟩,?_⟩
  · intro i j x e k
    rcases ord.2.2 i j (inDomain m e) (inDomain m k) with l|l|l
    · exact l
    · obtain ⟨t,w,_,b⟩ := h j x k
      exact (S.irrefl x (b i x ((w.read S.rows).mpr ⟨l,e⟩))).elim
    obtain ⟨t,w,_,b⟩ := h i x e
    exact (S.irrefl x (b j x ((w.read S.rows).mpr ⟨l,k⟩))).elim
  intro i x e
  obtain ⟨_,_,w,_⟩ := h i x e
  exact w

#print axioms rangeSequence
end LTF.CHOICE.Lift
