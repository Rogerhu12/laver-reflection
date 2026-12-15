import LTF.CHOICE.Truth

/-! The formula defining equality of names with the poset as a pair
of variable parameters. This lets a single formula be used at every
coordinate, even when the forcing order changes. -/
namespace LTF.CHOICE.Lift.Raw
open LTF.G
variable {X Γ : Type} {r : X → X → Prop}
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

theorem below (d₀ : Var id d) (g₀ : Var id g) (a : Var id p) (b : Var id x) :
    Pure r id (fun e => Below r (d e) (g e) (p e) (x e)) :=
  .both (.mem a d₀) (Pure.reads g₀ a b)

theorem active (d₀ : Var id d) (g₀ : Var id g)
    (a : Var id x) (b : Var id p) (t : Var id y) :
    Pure r id (fun e => Active r (d e) (g e) (x e) (p e) (y e)) := by
  unfold Active
  apply Pure.ex
  exact .both (.mem .top (.wk d₀))
    (.both (Pure.reads (.wk a) (.wk t) .top) (Pure.reads (.wk g₀) (.wk b) .top))

theorem matching (d₀ : Var id d) (g₀ : Var id g) (c₀ : Var id c)
    (p₀ : Var id p) (a : Var id x) (b : Var id y) :
    Pure r id (fun e => Match r (d e) (g e) (c e) (p e) (x e) (y e)) := by
  unfold Match
  apply Pure.all
  apply Pure.imp (below (.wk d₀) (.wk g₀) .top (.wk p₀))
  apply Pure.all
  apply Pure.imp (active (.wk (.wk d₀)) (.wk (.wk g₀)) (.wk (.wk a)) (.wk .top) .top)
  apply Pure.ex
  apply Pure.ex
  have k := Var.wk (Var.wk (Var.wk (Var.wk d₀)))
  have j := Var.wk (Var.wk (Var.wk (Var.wk g₀)))
  exact .both (below k j (.wk .top) (.wk (.wk (.wk .top))))
    (.both (active k j (.wk (.wk (.wk (.wk b)))) (.wk .top) .top)
      (pureCell (.wk (.wk (.wk (.wk c₀)))) (.wk .top) (.wk (.wk .top)) .top))

theorem certificate (d₀ : Var id d) (g₀ : Var id g) (c₀ : Var id c) :
    Pure r id (fun e => Certificate r (d e) (g e) (c e)) := by
  unfold Certificate
  apply Pure.all
  apply Pure.all
  apply Pure.all
  have u := Var.wk (Var.wk (Var.wk d₀))
  have v := Var.wk (Var.wk (Var.wk g₀))
  have w := Var.wk (Var.wk (Var.wk c₀))
  exact .imp (pureCell w (.wk (.wk .top)) (.wk .top) .top)
    (.both (matching u v w (.wk (.wk .top)) (.wk .top) .top)
      (matching u v w (.wk (.wk .top)) .top (.wk .top)))

theorem equates (d₀ : Var id d) (g₀ : Var id g) (p₀ : Var id p)
    (a : Var id x) (b : Var id y) :
    Pure r id (fun e => Equates r (d e) (g e) (p e) (x e) (y e)) := by
  unfold Equates
  apply Pure.ex
  exact .both (certificate (.wk d₀) (.wk g₀) .top)
    (pureCell .top (.wk p₀) (.wk a) (.wk b))

#print axioms equates
end LTF.CHOICE.Lift.Raw
