import LTF.CHOICE.Scope
import LTF.CHOICE.Truth

/-! The formula defining equality of names with the poset as a pair
of variable parameters. This lets a single formula be used at every
coordinate, even when the forcing order changes. -/
namespace LTF.CHOICE.Lift.Raw
open LTF.G
variable {X Γ : Type} [Scope X Γ] {r : X → X → Prop}
  {d g c p x y : Γ → X}

def Below (r : X → X → Prop) (d g q p : X) := r q d ∧ Reads r g q p

def Active (r : X → X → Prop) (d g x p a : X) :=
  ∃ s, r s d ∧ Reads r x a s ∧ Reads r g p s

def Match (r : X → X → Prop) (d g c p x y : X) :=
  ∀ q, Below r d g q p → ∀ a, Active r d g x q a →
    ∃ u b, Below r d g u q ∧ Active r d g y u b ∧ Cell r c u a b

def Certificate (r : X → X → Prop) (d g c : X) :=
  ∀ p x y, Cell r c p x y → Match r d g c p x y ∧ Match r d g c p y x

def Equates (r : X → X → Prop) (d g p x y : X) :=
  ∃ c, Certificate r d g c ∧ Cell r c p x y

theorem below (d₀ : SlotVar id d) (g₀ : SlotVar id g) (a : SlotVar id p) (b : SlotVar id x) :
    TypedPure r id (fun e => Below r (d e) (g e) (p e) (x e)) :=
  .both (.mem a d₀) (TypedPure.reads g₀ a b)

theorem active (d₀ : SlotVar id d) (g₀ : SlotVar id g)
    (a : SlotVar id x) (b : SlotVar id p) (t : SlotVar id y) :
    TypedPure r id (fun e => Active r (d e) (g e) (x e) (p e) (y e)) := by
  unfold Active
  apply TypedPure.ex
  exact .both (.mem .top (.wk d₀))
    (.both (TypedPure.reads (.wk a) (.wk t) .top) (TypedPure.reads (.wk g₀) (.wk b) .top))

theorem matching (d₀ : SlotVar id d) (g₀ : SlotVar id g) (c₀ : SlotVar id c)
    (p₀ : SlotVar id p) (a : SlotVar id x) (b : SlotVar id y) :
    TypedPure r id (fun e => Match r (d e) (g e) (c e) (p e) (x e) (y e)) := by
  unfold Match
  apply TypedPure.all
  apply TypedPure.imp (below (.wk d₀) (.wk g₀) .top (.wk p₀))
  apply TypedPure.all
  apply TypedPure.imp (active (.wk (.wk d₀)) (.wk (.wk g₀)) (.wk (.wk a)) (.wk .top) .top)
  apply TypedPure.ex
  apply TypedPure.ex
  have k := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk d₀)))
  have j := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk g₀)))
  exact .both (below k j (.wk .top) (.wk (.wk (.wk .top))))
    (.both (active k j (.wk (.wk (.wk (.wk b)))) (.wk .top) .top)
      (pureCell (.wk (.wk (.wk (.wk c₀)))) (.wk .top) (.wk (.wk .top)) .top))

theorem certificate (d₀ : SlotVar id d) (g₀ : SlotVar id g) (c₀ : SlotVar id c) :
    TypedPure r id (fun e => Certificate r (d e) (g e) (c e)) := by
  unfold Certificate
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.all
  have u := SlotVar.wk (SlotVar.wk (SlotVar.wk d₀))
  have v := SlotVar.wk (SlotVar.wk (SlotVar.wk g₀))
  have w := SlotVar.wk (SlotVar.wk (SlotVar.wk c₀))
  exact .imp (pureCell w (.wk (.wk .top)) (.wk .top) .top)
    (.both (matching u v w (.wk (.wk .top)) (.wk .top) .top)
      (matching u v w (.wk (.wk .top)) .top (.wk .top)))

theorem equates (d₀ : SlotVar id d) (g₀ : SlotVar id g) (p₀ : SlotVar id p)
    (a : SlotVar id x) (b : SlotVar id y) :
    TypedPure r id (fun e => Equates r (d e) (g e) (p e) (x e) (y e)) := by
  unfold Equates
  apply TypedPure.ex
  exact .both (certificate (.wk d₀) (.wk g₀) .top)
    (pureCell .top (.wk p₀) (.wk a) (.wk b))

#print axioms equates
end LTF.CHOICE.Lift.Raw
