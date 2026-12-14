import LTF.TOP3.MatrixDigitEq

/-! For order, the representatives are read at the equality
index one above the membership index. -/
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

theorem ltDigit (l : lt (LTF.H.pack 1 [x,y]) d)
    (a : Digit J w x n) (b' : Digit J w y m)
    (step : (Space L (Env.slots p d) K j).Step (num 3) w z)
    (t : Positive B v (LTF.H.pack 1 [x,y]) w) : lt n m := by
  obtain ⟨u,s⟩ := Stack.link (zero_le _) w.2.property
  obtain ⟨r,h,e⟩ := a.read s
  obtain ⟨k,c,v⟩ := b'.read s
  have g : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  have yes := (book.memHere (w := w) f l s h c).mp t
  have trace : Trace L (num 3) w.1.col z.1.col := Trace.ofStep step.1
  rw [numeral 2,numeral 1,numeral 0] at trace
  have bound := Scale.incLe (indexBound (w := w) s)
  have low := le_of_lt (lt_succ_self u)
  exact J.positive o pos bound (lt_succ_self _) trace (g.ok h) (g.ok c) a.1 b'.1
    (J.restrict bound low (trace.starts (J.low bound)) (g.ok h) (o.first.mpr a.1).1 e) v yes

omit pos in
theorem geDigit (l : lt (LTF.H.pack 1 [x,y]) d)
    (a : Digit J w x n) (b' : Digit J w y m)
    (step : (Space L (Env.slots p d) K j).Step (num 4) w z)
    (t : Negative B v (LTF.H.pack 1 [x,y]) w) : ¬ lt n m := by
  intro less
  obtain ⟨u,s⟩ := Stack.link (zero_le _) w.2.property
  obtain ⟨r,h,e⟩ := a.read s
  obtain ⟨k,c,v⟩ := b'.read s
  have g : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  have trace : Trace L (add (S (num 0)) (num 3)) w.1.col z.1.col := by
    rw [← numeral 0,← num_add]
    exact Trace.ofStep step.1
  obtain ⟨D,left,right⟩ := trace.split (g.ok h)
  have denied := book.memNo (w := w) f l s h c t left
  have bound := Scale.incLe (indexBound (w := w) s)
  have low := le_trans (le_of_lt (lt_succ_self u)) bound
  have xn := (o.first.mpr a.1).1
  have ym := (o.first.mpr b'.1).1
  have seen := left.starts (J.low bound)
  have p₁ := J.symm bound seen (g.ok h) xn e
  have p₂ := J.symm bound seen (g.ok c) ym v
  have hit : (J.mem u).holds (beta n,beta m) w.1.col :=
    (J.atBeta o b'.1).mpr ⟨n,less,J.refl low (left.starts (J.low low)) xn⟩
  rw [numeral 2,numeral 1,numeral 0] at right
  exact J.replaceMem bound (lt_succ_self u) right
    (left.keep xn) (left.keep ym) (left.keep (g.ok h)) (left.keep (g.ok c))
    (left.retain (A := J.level (S u)) (J.low bound) xn (g.ok h) p₁)
    (left.retain (A := J.level (S u)) (J.low bound) ym (g.ok c) p₂)
    (left.retain (A := J.mem u) (J.low low) xn ym hit) denied

#print axioms ltDigit
#print axioms geDigit
end LTF.TOP3.Command.Age.Matrix
