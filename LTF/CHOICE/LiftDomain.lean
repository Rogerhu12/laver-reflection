import LTF.CHOICE.Scope
import LTF.CHOICE.LiftSlots

/-! Building the carrier of the next forcing from its prefix and the
tables of names and direct cuts. Both inverse and direct limits use
the same bounded separation. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {A : Parameters X}
  {tail levels direct d k l n : X}

namespace Stock

theorem extraFormula (r : X → X → Prop) (tail : X) :
    Formula r (fun p y => Ladder.Extra r p tail y) := by
  intro Δ instScope p y hp hy
  unfold Ladder.Extra
  apply TypedPure.both
  · apply TypedPure.all
    exact .imp (.mem .top (.wk hp)) (.mem .top (.wk hy))
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.imp (.mem .top (.wk hy))
    apply TypedPure.either (.mem .top (.wk hp))
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param tail)) (TypedPure.op (.wk .top) .top (.wk (.wk .top)))
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.param tail))
  apply TypedPure.all
  apply TypedPure.all
  have w := SlotVar.wk (SlotVar.wk (SlotVar.wk hy))
  exact .imp (TypedPure.reads w (.wk (.wk .top)) (.wk .top))
    (.imp (TypedPure.reads w (.wk (.wk .top)) .top) (.eq (.wk .top) .top))

theorem boundedFormula (r : X → X → Prop) (tail : X) :
    Formula r (Ladder.Bounded r tail) := by
  intro Δ instScope y b hy hb
  unfold Ladder.Bounded
  apply TypedPure.ex
  apply TypedPure.both (.mem .top (.wk hb))
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk (.wk hb)))
  apply TypedPure.imp (.mem .top (.param tail))
  apply TypedPure.all
  exact .imp (TypedPure.reads (.wk (.wk (.wk hy))) (.wk .top) .top)
    (.mem (.wk .top) (.wk (.wk .top)))

def Candidate (P : Poset r) (tail direct f y : X) :=
  (∃ p, r p P.base ∧ Ladder.Extra r p tail y) ∧
  (∀ b, r b direct → Ladder.Bounded r tail y b) ∧
  ∀ i n, r i tail → Reads r y i n → Reads r f i n

theorem candidatePure (P : Poset r) (tail direct f : X) :
    TypedPure r id (Candidate P tail direct f) := by
  unfold Candidate
  apply TypedPure.both
  · apply TypedPure.ex
    exact .both (.mem .top (.param P.base)) (extraFormula r tail .top (.wk .root))
  apply TypedPure.both
  · apply TypedPure.all
    exact .imp (.mem .top (.param direct)) (boundedFormula r tail (.wk .root) .top)
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (.mem (.wk .top) (.param tail))
    (.imp (TypedPure.reads (.wk (.wk .root)) (.wk .top) .top) (TypedPure.reads (.param f) (.wk .top) .top))

theorem carrier (S : Sets r) (P : Poset r) (tail direct f : X) :
    ∃ a, ∀ y, r y a ↔ Candidate P tail direct f y := by
  obtain ⟨t,h⟩ := S.union P.base
  obtain ⟨u,e⟩ := S.rows.join t f
  obtain ⟨v,k⟩ := S.power u
  obtain ⟨a,m⟩ := S.sep _ (candidatePure P tail direct f) v
  refine ⟨a,fun y => (m y).trans ⟨And.right,fun d => ⟨?_,d⟩⟩⟩
  obtain ⟨⟨p,l,o⟩,_,g⟩ := d
  apply (k y).mpr
  intro z b
  apply (e z).mpr
  rcases o.2.1 z b with c|⟨i,n,j,r'⟩
  · exact .inl ((h z).mpr ⟨p,l,c⟩)
  obtain ⟨z',w,q⟩ := g i n j ⟨z,b,r'⟩
  right
  rwa [S.pairEq r' q]

end Stock
#print axioms Stock.carrier
end LTF.CHOICE.Lift
