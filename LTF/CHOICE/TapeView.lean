import LTF.CHOICE.TapeInitialTable

namespace LTF.CHOICE.Through
open G TOP2 Collapse
open LTF.H6.Atomic (Tagged Node)
variable {X Y Z : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : Z → Z → Prop}
  {i : X → Z} {j : Y → Z} {h : X → Y} {ω a b e : Z} {V : X}

structure View (r : X → X → Prop) (s : Y → Y → Prop) (t : Z → Z → Prop)
    (i : X → Z) (j : Y → Z) (h : X → Y) (ω a b e : Z) (V : X) : Prop where
  left : Base r
  right : Base s
  base : Base t
  I : Initial r t i
  J : Initial s t j
  lift : Elementary r s h
  small : Regular t a
  large : Regular t b
  source : i V = base.stage a
  target : j (h V) = base.stage b
  low : t ω a
  high : t a b
  nums : ∀ n, t n ω ↔ LTF.B.ArithGraph.InOmega t n
  fix : ∀ n, t (i n) ω → j (h n) = i n
  map : MapsTo t e (i V) (j (h V))
  act : ∀ x, r x V → Reads t e (i x) (j (h x))

def Fixed (i : X → Z) (j : Y → Z) (h : X → Y) (z : Z) :=
  ∀ x, i x = z → j (h x) = z

namespace View
variable (d : View r s t i j h ω a b e V)
include d

theorem src : RankBound t (i V) := by
  rw [d.source]
  exact rankBound d.small.limit (Scheme.stageIff.mpr (d.base.stageAt d.small.limit.1))

theorem tgt : RankBound t (j (h V)) := by
  rw [d.target]
  exact rankBound d.large.limit (Scheme.stageIff.mpr (d.base.stageAt d.large.limit.1))

theorem number {x : Z} (n : B.ArithGraph.InOmega t x) : Fixed i j h x := by
  rintro u rfl
  exact d.fix u ((d.nums _).mpr n)

theorem numeral {n : Nat} {x : Z} (m : B.IsNum t n x) : Fixed i j h x := by
  apply d.number
  apply (TOP3.Critical.natural _).mpr
  intro u z f
  induction n generalizing x with
  | zero => exact z _ m
  | succ n ih =>
    obtain ⟨y,k,o⟩ := m
    exact f y (ih k) x o

theorem fixedPair {x y p : Z} (fx : Fixed i j h x) (fy : Fixed i j h y) (m : OP t x y p) :
    Fixed i j h p := by
  rintro u rfl
  obtain ⟨l,k,rfl,rfl,o⟩ := d.I.pair_down m
  have q := d.J.pair_up ((Shift.pair d.lift u l k).mp o)
  rw [fx l rfl,fy k rfl] at q
  exact d.base.toSets.pairEq q m

theorem fixedTag {x p : Z} {n : Nat} (fx : Fixed i j h x) (m : Tagged t n p x) :
    Fixed i j h p := by
  obtain ⟨z,k,g⟩ := m
  exact d.fixedPair (d.numeral k) fx g

theorem fixedNode {x y p : Z} {n : Nat} (fx : Fixed i j h x) (fy : Fixed i j h y)
    (m : Node t n p x y) : Fixed i j h p := by
  obtain ⟨z,k,g⟩ := m
  exact d.fixedTag (d.fixedPair fx fy k) g

#print axioms fixedNode
end View
end LTF.CHOICE.Through
