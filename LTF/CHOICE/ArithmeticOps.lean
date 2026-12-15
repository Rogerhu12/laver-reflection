import LTF.CHOICE.IterateUnique

namespace LTF.CHOICE.Arithmetic
open G Poset
variable {X : Type} {r : X → X → Prop} {x y t : X}

theorem familyDef {m : X → X → Prop} {k : X → X → X → Prop}
    (db : Binary r m) (dd : Formula₃ r k) :
    Formula₃ r (fun a => Iterate r (m a) (k a)) := by
  intro Γ a y z h i j
  unfold Iterate
  apply Pure.ex
  apply Pure.ex
  apply Pure.ex
  apply Pure.both (nextDef (.wk (.wk (.wk i))) (.wk (.wk .top)))
  apply Pure.both (functionDef (.wk .top) (.wk (.wk .top)))
  apply Pure.both (emptyDef .top)
  apply Pure.both
  · apply Pure.ex
    exact .both (db (.wk (.wk (.wk (.wk h)))) .top) (Pure.reads (.wk (.wk .top)) (.wk .top) .top)
  apply Pure.both (Pure.reads (.wk .top) (.wk (.wk (.wk i))) (.wk (.wk (.wk j))))
  apply Pure.all
  apply Pure.imp (.mem .top (.wk (.wk (.wk (.wk i)))))
  apply Pure.ex
  apply Pure.ex
  apply Pure.ex
  exact .both (nextDef (.wk (.wk (.wk .top))) (.wk (.wk .top)))
    (.both (Pure.reads (.wk (.wk (.wk (.wk (.wk .top))))) (.wk (.wk (.wk .top))) (.wk .top))
      (.both (Pure.reads (.wk (.wk (.wk (.wk (.wk .top))))) (.wk (.wk .top)) .top) (dd (.wk (.wk (.wk (.wk (.wk (.wk (.wk h))))))) (.wk .top) .top)))


theorem plusDef : Formula₃ r (Plus r) := by
  apply familyDef (m := fun x a => x = a) (k := fun _ => Next r)
  · intro Γ a b i j
    exact .eq i j
  intro Γ a b c _ i j
  exact nextDef i j

theorem timesDef : Formula₃ r (Times r) := by
  apply familyDef (m := fun _ => EmptyAt r) (k := fun x a v => Plus r a x v)
  · intro Γ a b _ j
    exact emptyDef j
  intro Γ a b c h i j
  exact plusDef i h j

variable (B : Base r) (ind : InductiveSet r t)
include B ind

theorem plusOp (h : Natural r x) : Operation r (Plus r x) := by
  have eq : Seed r (fun a => x = a) := by
    refine ⟨?_,⟨x,h,rfl⟩,fun _ _ m k => m.symm.trans k⟩
    intro Γ a i
    exact .eq (.param x) i
  exact iterOp B ind eq (nextOp B)

theorem timesOp (h : Natural r x) : Operation r (Times r x) := by
  have op : Operation r (fun a v => Plus r a x v) := by
    refine ⟨?_,fun _ n => (plusOp B ind n).total x h,
      fun _ n => (plusOp B ind n).single x h⟩
    intro Γ a v i j
    exact plusDef i (.param x) j
  exact iterOp B ind (emptySeed B ind) op

theorem powerOp (h : Natural r x) : Operation r (Power r x) := by
  have op : Operation r (fun a v => Times r a x v) := by
    refine ⟨?_,fun _ n => (timesOp B ind n).total x h,
      fun _ n => (timesOp B ind n).single x h⟩
    intro Γ a v i j
    exact timesDef i (.param x) j
  exact iterOp B ind (oneSeed B ind) op

#print axioms powerOp
end LTF.CHOICE.Arithmetic
