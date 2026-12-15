import LTF.CHOICE.Scope
import LTF.CHOICE.LiftTailRise

/-! Restricting the name of a descending sequence to a single
condition. Each stem decides at most one value per index, and any
two decisions admit a further witness of their comparison. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}
open Collapse
variable {D : X → X → X → Prop} {μ : X}

def Decides (P L : Poset r) (cut μ : X) (D : X → X → X → Prop) (s : X) :=
  ∀ i x, r i μ → r x L.base → D i s x →
    (∀ y, r y L.base → D i s y → x = y) ∧
    ∀ j y, r j μ → r y L.base → D j s y → r i j →
      ∃ t, P.Below t s ∧ Witness P L cut t y x

theorem decidesPure (P L : Poset r) (cut μ : X) (d : Relation r D)
    {Γ : Type} [Scope X Γ] {s : Γ → X} (hs : SlotVar id s) : TypedPure r id (fun e => Decides P L cut μ D (s e)) := by
  unfold Decides
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.imp (.mem (.wk .top) (.param μ))
  apply TypedPure.imp (.mem .top (.param L.base))
  apply TypedPure.imp (d (.wk .top) (.wk (.wk hs)) .top)
  apply TypedPure.both
  · apply TypedPure.all
    exact .imp (.mem .top (.param L.base))
      (.imp (d (.wk (.wk .top)) (.wk (.wk (.wk hs))) .top) (.eq (.wk .top) .top))
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.imp (.mem (.wk .top) (.param μ))
  apply TypedPure.imp (.mem .top (.param L.base))
  apply TypedPure.imp (d (.wk .top) (.wk (.wk (.wk (.wk hs)))) .top)
  apply TypedPure.imp (.mem (.wk (.wk (.wk .top))) (.wk .top))
  apply TypedPure.ex
  exact .both (P.pureBelow .top (.wk (.wk (.wk (.wk (.wk hs))))))
    (witnessFormula P L cut .top (.wk .top) (.wk (.wk (.wk .top))))

theorem chooseStem (e : Stored π cut) (R : Residual π C S) (d : Relation r D)
    {f : C.Universe} (m : MapsTo C.mem f (C.check S μ) R.tail.base)
    (desc : Descending R.tail f)
    (read : ∀ i y, Reads C.mem f (C.check S i) (C.check S y) ↔ ∃ s : P.Cond, H s ∧ D i s.val y) :
    ∃ p : P.Cond, H p ∧ ∀ s : P.Cond, P.order.le s p → Decides P L cut μ D s.val := by
  have ok (s : P.Cond) (hs : H s) : Decides P L cut μ D s.val := by
    intro i x _ mx a
    have u := (read i x).mpr ⟨s,hs,a⟩
    constructor
    · intro y _ b
      exact C.checkInject S x y (single m u ((read i y).mpr ⟨s,hs,b⟩))
    intro j y _ my b l
    have v := (read j y).mpr ⟨s,hs,b⟩
    obtain ⟨t,ht,k,_,w⟩ := (R.graph ⟨y,my⟩ ⟨x,mx⟩).mp
      (desc _ _ _ _ (((C.initial S).edge _ _).mp l) u v)
    obtain ⟨z,_,g,h⟩ := C.gen.directed hs ht
    have a' := P.order.trans h k
    have b' : L.order.le (π.splice ⟨y,my⟩ z) ⟨x,mx⟩ :=
      L.order.trans (π.refineSplice k h) w
    refine ⟨z.val,⟨z.property,g⟩,(witnessIff e z ⟨y,my⟩ ⟨x,mx⟩).mpr ⟨a',?_,b'⟩⟩
    have l' := π.mono b'
    rwa [π.cut a'] at l'
  obtain ⟨p,hp,n|n⟩ := Poset.chooseSide C (fun s => ¬ Decides P L cut μ D s)
    (fun hs => .neg (decidesPure P L cut μ d hs))
  · exact (n (ok p hp)).elim
  exact ⟨p,hp,fun s l => Classical.byContradiction (n s.val ⟨s.property,l⟩)⟩

#print axioms chooseStem
end LTF.CHOICE.Lift
