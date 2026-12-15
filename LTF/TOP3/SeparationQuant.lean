import LTF.TOP3.SeparationIff

/-! The output is installed after one step. The two quantifiers and
the biconditional then use the same output on every challenge. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X d b i j k q x y n a v r c : M}
  {T : Table s t} {P : Slots T h M} {p : Env.Finite P b} {L : Series T h H l}
  {raw : M → M → M → Prop}
variable {w u z : Point L (Env.slots p d)}

variable (hi : lt d H) (logic : Logic d (Test.top (Point.frame L (Env.slots p d)))
    (CheckAt L p v hi) (Env.edit p d).under)
  (g : Good L (Env.edit p d) (Env.atom L d b raw) v d)
include logic g

theorem quantify (lo : lt (quant n (condition n i k c)) d) (distinct : Indices n i k)
    (test : Captures p raw w hi (conjLow (iffLow (subLow lo)).2).2 v a n y)
    (load : Env.At d b w.arg i a)
    (same : Unchanged (Test.top (Point.frame L (Env.slots p d)))
      ((Env.edit p d).under k) (CheckAt L p v hi c))
    (orig : trackName w test.1 k k u)
    (e : Point.Step (num 6) u z) :
    (CheckAt L p v hi (quant n (condition n i k c))).pos z := by
  apply logic.allYes (D := trackName w test.1 k k) (k := 5) lo e orig
  rintro u v z step ⟨j,t⟩ alt
  exact iffPositive hi logic g (subLow lo) distinct test load same
    ⟨j,t.atArg distinct.third alt rfl⟩ step

theorem openValid (lo : lt (opening n i k c) d) (distinct : Indices n i k)
    (same : Unchanged (Test.top (Point.frame L (Env.slots p d)))
      ((Env.edit p d).under k) (CheckAt L p v hi c))
    (supply : ∀ w u : Point L (Env.slots p d), Point.Step (num 1) w u →
      ∀ a, P.ok (w.col (num 0)) a → ∀ hc : lt c d,
      ∃ y, Captures p raw w hi hc v a n y) :
    LTF.TOP3.Command.Valid (Test.top (Point.frame L (Env.slots p d))) (CheckAt L p v hi)
      (num 10) (opening n i k c) := by
  apply logic.validAll (k := 9) lo
  apply validAt
  intro w z path
  obtain ⟨u,e,last⟩ := Frame.parts (i := 1) (j := 8) path
  have q := subLow lo
  have l := exLow q
  obtain ⟨a,load⟩ := Env.Good.get w.valid (varLow lo)
  have hc := (conjLow (iffLow (subLow l.2)).2).2
  obtain ⟨y,t⟩ := supply w u e a (Env.Good.ok w.valid load) hc
  obtain ⟨r,alt,m⟩ := enter w t.1 e k l.1
  apply logic.exLater (k := 6) q last alt
  intro v step
  exact quantify hi logic g l.2 distinct t load same m step

#print axioms openValid
end LTF.TOP3.Command.Heredity
