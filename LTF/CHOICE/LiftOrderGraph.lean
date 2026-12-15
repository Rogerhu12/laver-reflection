import LTF.CHOICE.Scope
import LTF.CHOICE.LiftFamily

/-! Separation constructs the order as an actual set of pairs of
conditions. Transitivity uses only the order rules of the earlier
prefixes. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {A : Parameters X}
  {tail levels direct d k l n : X}

namespace Stock

variable {x y z : X}

namespace Family
variable (F : Family D tail direct f a)

def Compare (P : Poset r) (tail : X) (R : X → X → X → Prop) (x y : X) :=
  (∃ p q, r p P.base ∧ r q P.base ∧ Ladder.Extra r p tail x ∧
    Ladder.Extra r q tail y ∧ Reads r P.graph p q) ∧
  ∀ i, r i tail → R i x y

theorem compareFormula (P : Poset r) (tail : X) {R : X → X → X → Prop}
    (d : Formula₃ r R) : Formula r (Compare P tail R) := by
  intro Δ instScope x y hx hy
  unfold Compare
  apply TypedPure.both
  · apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param P.base)) (.both (.mem .top (.param P.base))
      (.both (extraFormula r tail (.wk .top) (.wk (.wk hx)))
        (.both (extraFormula r tail .top (.wk (.wk hy)))
          (TypedPure.reads (.param P.graph) (.wk .top) .top))))
  apply TypedPure.all
  exact .imp (.mem .top (.param tail)) (d .top (.wk hx) (.wk hy))

theorem compare {R : X → X → X → Prop} (m : Tests D R) (x y : Point r a) :
    Compare P tail R x.val y.val ↔ F.Le x y := by
  have h (i : Sites r tail) : R i.val x.val y.val ↔ F.Local i x y :=
    m (p := F.cut i x) (F.base i) (F.order i) (F.trimmed i x) ((F.extra x).2.2 _ i.property)
  constructor
  · rintro ⟨⟨p,q,b,c,d,e,k⟩,l⟩
    refine ⟨?_,fun i => (h i).mp (l _ i.property)⟩
    rw [F.unique x ⟨p,b⟩ d,F.unique y ⟨q,c⟩ e]
    exact k
  rintro ⟨k,l⟩
  exact ⟨⟨_,_,(F.head x).property,(F.head y).property,F.extra x,F.extra y,k⟩,
    fun i b => (h ⟨i,b⟩).mpr (l _)⟩

theorem graph (w : Rich r) :
    ∃ g, ∀ x y : Point r a, Reads r g x.val y.val ↔ F.Le x y := by
  obtain ⟨R,d,k⟩ := tests F.sets w D tail
  obtain ⟨g,_,m⟩ := F.sets.pack (compareFormula P tail d) a a
  refine ⟨g,?_⟩
  intro x y
  rw [m,and_iff_right x.property,and_iff_right y.property]
  exact F.compare k x y

def ordered (g : X) (k : ∀ x y : Point r a, Reads r g x.val y.val ↔ F.Le x y)
    (h : F.Earlier) : Poset r where
  base := a
  graph := g
  refl := fun x m => (k ⟨x,m⟩ ⟨x,m⟩).mpr (F.refl _)
  trans := by
    intro x y z mx my mz l m
    exact (k ⟨x,mx⟩ ⟨z,mz⟩).mpr (F.trans h
      ((k ⟨x,mx⟩ ⟨y,my⟩).mp l) ((k ⟨y,my⟩ ⟨z,mz⟩).mp m))

end Family
end Stock
#print axioms Stock.Family.graph
#print axioms Stock.Family.ordered
end LTF.CHOICE.Lift
