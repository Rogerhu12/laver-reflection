import LTF.CHOICE.Scope
import LTF.CHOICE.PartialRule

namespace LTF.CHOICE.Recursion
open G
variable {X : Type} {r : X → X → Prop} {F : X → X → X → Prop}
  {x y z f : X}

def Progress (r : X → X → Prop) (F : X → X → X → Prop) :=
  ∀ x f, Ordinal r x → Prefix r F x f → ∃ y, Exact F x f y

namespace PartialRule
variable (R : PartialRule r F) (B : Base r)
include R B

theorem certified (p : Progress r F) (h : History r (Complete F) f) (o : Ordinal r x)
    (e : Reads r f x y) : Exact F x f y := by
  let U := fun i => Ordinal r i → ∀ t, Reads r f i t → Exact F i f t
  have u : TypedPure r id U := by
    unfold U
    apply TypedPure.imp (Base.ordinalPure .root)
    apply TypedPure.all
    exact .imp (TypedPure.reads (.param f) (.wk .root) .top)
      (R.exactFormula (.wk .root) (.param f) .top)
  suffices U x from this o y e
  apply B.induct u
  intro i ih ord t read
  obtain ⟨total,test⟩ := h i t read
  rcases test with good|bad
  · exact good
  exact (bad.1 (p i f ord ⟨total,fun j m => ih _ m (ord.down m)⟩)).elim

theorem prefixExists (p : Progress r F) (o : Ordinal r x) : ∃ f, Prefix r F x f := by
  obtain ⟨g,h,total⟩ := merge B R.extendRule (x := x)
    (fun i _ => recursion B R.extendRule i)
  exact ⟨g,total,fun i m _ e => R.certified B p h (o.down m) e⟩

theorem consistent (o : Ordinal r x) {g : X} (h : Prefix r F x f) (k : Prefix r F x g) :
    SameAt r x f g := by
  let U := fun i => r i x → ∀ a b, Reads r f i a → Reads r g i b → a = b
  have u : TypedPure r id U := by
    unfold U
    apply TypedPure.imp (.mem .root (.param x))
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (TypedPure.reads (.param f) (.wk (.wk .root)) (.wk .top))
      (.imp (TypedPure.reads (.param g) (.wk (.wk .root)) .top) (.eq (.wk .top) .top))
  have v (i : X) : U i := by
    apply B.induct u
    intro j ih m a b e d
    have t : SameAt r j f g := by
      intro l n z
      have low := o.1 j m l n
      constructor
      · intro t
        obtain ⟨w,q⟩ := k.1 l low
        rwa [ih l n low _ _ t q]
      intro t
      obtain ⟨w,q⟩ := h.1 l low
      rwa [← ih l n low _ _ q t]
    exact (R.change t (h.2 j m a e)).2 b (k.2 j m b d).1
  intro i m z
  constructor
  · intro e
    obtain ⟨w,t⟩ := k.1 i m
    rwa [v i m _ _ e t]
  intro e
  obtain ⟨w,t⟩ := h.1 i m
  rwa [← v i m _ _ t e]

end PartialRule
#print axioms PartialRule.prefixExists
end LTF.CHOICE.Recursion
