import LTF.TOP3.MatrixTwin

/-! Exact comparison of the two signs through the Boolean cases,
a binder with two possibly distinct labels, and the fallback leaf. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

variable (g : Lines L e atom K R B v d)
include g

theorem pairFlip (f : lt (opposite a) d) (k : lt (opposite b) d)
    (t : Corresponds L P K R B v F a b) :
    Corresponds L P K R B v F (opposite a) (opposite b) := by
  have q := Rank.oppositeAt a
  have w := Rank.oppositeAt b
  refine pairedRead g f k ⟨q.1.trans (t.1.2.trans w.1.symm),
    q.2.trans (t.1.1.trans w.2.symm)⟩ ?_ ?_
  · rw [q.1]
    intro x h i j y z l r s
    rw [readYes,readYes,reverseCase,reverseCase]
    exact t.2.2 x h i j y z l r s
  rw [q.2]
  intro x h i j y z l r s
  rw [readNo,readNo,reverseCase,reverseCase]
  exact t.2.1 x h i j y z l r s

theorem pairArrow (f : lt (arrow a b) d) (k : lt (arrow x y) d)
    (wide : Wide R H (arrow a b))
    (rank : Rank.yes (arrow a b) = Rank.yes (arrow x y) ∧
      Rank.no (arrow a b) = Rank.no (arrow x y))
    (l : Corresponds L P K R B v F a x) (r : Corresponds L P K R B v F b y) :
    Corresponds L P K R B v F (arrow a b) (arrow x y) := by
  have w := Rank.arrowAt a b
  refine pairedRead g f k rank ?_ ?_
  · intro u h i j m n p q t
    rw [readYes,readYes,arrowCase,arrowCase,joinYes,joinYes,
      ← rank.1,← l.1.2,← r.1.1]
    exact ((l.2.2.earlierAt w.1.low.1 wide.1).disjoin
      (r.2.1.earlierAt w.1.low.2 wide.1)) u h i j m n p q t
  intro u h i j m n p q t
  rw [readNo,readNo,arrowCase,arrowCase,joinNo,joinNo,
    ← rank.2,← l.1.1,← r.1.2]
  exact ((l.2.1.earlierAt w.2.low.1 wide.2).conjoin
    (r.2.2.earlierAt w.2.low.2 wide.2)) u h i j m n p q t

theorem pairBind (f : lt (quant i a) d) (k : lt (quant j b) d)
    (wide : Wide R H (quant i a)) (move : Portable P F)
    (rank : Rank.no a = Rank.no b)
    (neg : Twin L P K R (Rank.no a) F
      (counter L e R (Rank.no a) i (minus B v a))
      (counter L e R (Rank.no a) j (minus B v b))) :
    Corresponds L P K R B v F (quant i a) (quant j b) := by
  have q := Rank.universalAt i a
  have w := Rank.universalAt j b
  have l := wide.1
  rw [q.1] at l
  refine pairedRead g f k ⟨q.1.trans ((congrArg S rank).trans w.1.symm),
    q.2.trans (rank.trans w.2.symm)⟩ ?_ ?_
  · rw [q.1]
    intro u h i₀ j₀ m n p z t
    rw [readYes,readYes,quantCase,quantCase,bindYes,bindYes,bindNo,bindNo,← rank]
    exact neg.denyAt move l u h i₀ j₀ m n p z t
  rw [q.2]
  intro u h i₀ j₀ m n p z t
  rw [readNo,readNo,quantCase,quantCase,bindNo,bindNo,← rank]
  exact neg u h i₀ j₀ m n p z t

theorem pairLeaf (f : lt a d) (k : lt b d) (wide : Wide R H a)
    (move : Portable P F) (ha : ¬ Height.Nonleaf a) (hb : ¬ Height.Nonleaf b)
    (pos : Twin L P K R (num 0) F (atom a) (atom b)) :
    Corresponds L P K R B v F a b := by
  have q := Rank.leafAt ha
  have w := Rank.leafAt hb
  have l := wide.2
  rw [q.2,numeral 0] at l
  refine pairedRead g f k ⟨q.1.trans w.1.symm,q.2.trans w.2.symm⟩ ?_ ?_
  · rw [q.1]
    intro u h i j m n p z t
    rw [readYes,readYes,leafCase _ _ _ _ ha,leafCase _ _ _ _ hb]
    exact pos u h i j m n p z t
  rw [q.2,numeral 0]
  intro u h i j m n p z t
  rw [readNo,readNo,leafCase _ _ _ _ ha,leafCase _ _ _ _ hb]
  exact pos.denyAt move l u h i j m n p z t

#print axioms pairArrow
#print axioms pairBind
end LTF.TOP3.Command.Age.Matrix
