import LTF.TOP3.MatrixDigit

/-! The two readings of an equality on numeral representatives
recover numerical equality and inequality from this same table. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


open Relative (Relation Scale Look spanSize spanLe Trace)
open Relative.Assembly (Reads Member)
open Env (At)
open Heredity (Rows)
variable {raw : M → M → M → Prop} {E : Rows P raw} {A : Look P raw}
  {J : Scale L E A (S K)} {p : Env.Finite P b}
  {w z : StateAt L (Env.slots p d) K j}
  {C D : M → M} {Q : Relation P r} {t₀ : M}

open Names (beta Ok Depth)
open Heredity (Original)
variable {rank : M → M}
variable (o : Original P raw rank) (pos : lt (num 0) h) (book : Book J U)
  (f : Lines L (Env.edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
include o pos book f

theorem eqDigit (l : lt (equal x y) d)
    (a : Digit J w x n) (b' : Digit J w y m)
    (step : (Space L (Env.slots p d) K j).Step (num 4) w z)
    (t : Positive B v (equal x y) w) : n = m := by
  obtain ⟨u,s⟩ := Stack.link (zero_le _) w.2.property
  obtain ⟨r,h,e⟩ := a.read s
  obtain ⟨k,c,v⟩ := b'.read s
  have g : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  have yes := (book.eqHere (w := w) f l s h c).mp t
  have trace : Trace L (add (num 2) (num 2)) w.1.col z.1.col := by
    rw [← num_add]
    exact Trace.ofStep step.1
  obtain ⟨D,left,right⟩ := trace.split (g.ok h)
  rw [numeral 1,numeral 0] at left right
  have bound := Scale.incLe (indexBound (w := w) s)
  have xn := (o.first.mpr a.1).1
  have ym := (o.first.mpr b'.1).1
  have ne := left.retain (A := J.level (S u)) (J.low bound) (g.ok h) xn e
  have me := J.after bound left (g.ok h) (g.ok c) ym yes v
  have ge := le_of_lt (left.forward.before (zero_le _) (zero_le _))
  have top := left.stop.bound (zero_le _)
  exact J.number o pos bound right (left.keep (g.ok h))
    ⟨top,a.1.2.mono ge ge⟩ ⟨top,b'.1.2.mono ge ge⟩ ne me

omit pos in
theorem neDigit (l : lt (equal x y) d)
    (a : Digit J w x n) (b' : Digit J w y m)
    (step : (Space L (Env.slots p d) K j).Step (num 3) w z)
    (t : Negative B v (equal x y) w) : n ≠ m := by
  rintro rfl
  obtain ⟨u,s⟩ := Stack.link (zero_le _) w.2.property
  obtain ⟨r,h,e⟩ := a.read s
  obtain ⟨k,c,v⟩ := b'.read s
  have g : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  have trace : Trace L (add (S (num 0)) (num 2)) w.1.col z.1.col := by
    rw [← numeral 0,← num_add]
    exact Trace.ofStep step.1
  obtain ⟨D,left,right⟩ := trace.split (g.ok h)
  have denied := book.eqNo (w := w) f l s h c t left
  have bound := Scale.incLe (indexBound (w := w) s)
  have xn := (o.first.mpr a.1).1
  have back := J.symm bound (left.starts (J.low bound)) (g.ok c) xn v
  rw [numeral 1,numeral 0] at right
  exact J.trans bound right (left.keep (g.ok h)) (left.keep xn) (left.keep (g.ok c))
    (left.retain (A := J.level (S u)) (J.low bound) (g.ok h) xn e)
    (left.retain (A := J.level (S u)) (J.low bound) xn (g.ok c) back) denied

#print axioms eqDigit
#print axioms neDigit
end LTF.TOP3.Command.Age.Matrix
