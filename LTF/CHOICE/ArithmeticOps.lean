import LTF.CHOICE.Scope
import LTF.CHOICE.IterateUnique

namespace LTF.CHOICE.Arithmetic
open G Poset
variable {X : Type} {r : X → X → Prop} {x y t : X}

theorem familyDef {m : X → X → Prop} {k : X → X → X → Prop}
    (db : Binary r m) (dd : Formula₃ r k) :
    Formula₃ r (fun a => Iterate r (m a) (k a)) := by
  intro Γ instScope a y z h i j
  unfold Iterate
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.both (nextDef (.wk (.wk (.wk i))) (.wk (.wk .top)))
  apply TypedPure.both (functionDef (.wk .top) (.wk (.wk .top)))
  apply TypedPure.both (emptyDef .top)
  apply TypedPure.both
  · apply TypedPure.ex
    exact .both (db (.wk (.wk (.wk (.wk h)))) .top) (TypedPure.reads (.wk (.wk .top)) (.wk .top) .top)
  apply TypedPure.both (TypedPure.reads (.wk .top) (.wk (.wk (.wk i))) (.wk (.wk (.wk j))))
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk (.wk (.wk (.wk i)))))
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (nextDef (.wk (.wk (.wk .top))) (.wk (.wk .top)))
    (.both (TypedPure.reads (.wk (.wk (.wk (.wk (.wk .top))))) (.wk (.wk (.wk .top))) (.wk .top))
      (.both (TypedPure.reads (.wk (.wk (.wk (.wk (.wk .top))))) (.wk (.wk .top)) .top) (dd (.wk (.wk (.wk (.wk (.wk (.wk (.wk h))))))) (.wk .top) .top)))


theorem plusDef : Formula₃ r (Plus r) := by
  apply familyDef (m := fun x a => x = a) (k := fun _ => Next r)
  · intro Γ instScope a b i j
    exact .eq i j
  intro Γ instScope a b c _ i j
  exact nextDef i j

theorem timesDef : Formula₃ r (Times r) := by
  apply familyDef (m := fun _ => EmptyAt r) (k := fun x a v => Plus r a x v)
  · intro Γ instScope a b _ j
    exact emptyDef j
  intro Γ instScope a b c h i j
  exact plusDef i h j

variable (B : Base r) (ind : InductiveSet r t)
include B ind

theorem plusOp (h : Natural r x) : Operation r (Plus r x) := by
  have eq : Seed r (fun a => x = a) := by
    refine ⟨?_,⟨x,h,rfl⟩,fun _ _ m k => m.symm.trans k⟩
    intro Γ instScope a i
    exact .eq (.param x) i
  exact iterOp B ind eq (nextOp B)

theorem timesOp (h : Natural r x) : Operation r (Times r x) := by
  have op : Operation r (fun a v => Plus r a x v) := by
    refine ⟨?_,fun _ n => (plusOp B ind n).total x h,
      fun _ n => (plusOp B ind n).single x h⟩
    intro Γ instScope a v i j
    exact plusDef i (.param x) j
  exact iterOp B ind (emptySeed B ind) op

theorem powerOp (h : Natural r x) : Operation r (Power r x) := by
  have op : Operation r (fun a v => Times r a x v) := by
    refine ⟨?_,fun _ n => (timesOp B ind n).total x h,
      fun _ n => (timesOp B ind n).single x h⟩
    intro Γ instScope a v i j
    exact timesDef i (.param x) j
  exact iterOp B ind (oneSeed B ind) op

#print axioms powerOp
end LTF.CHOICE.Arithmetic
