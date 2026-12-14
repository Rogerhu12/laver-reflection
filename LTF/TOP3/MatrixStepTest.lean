import LTF.TOP3.MatrixStepDigit
import LTF.TOP3.NameInfLaw

/-! A discrepancy between a true successor and the successor
of any representative is ruled out on the available trace.
The preceding digit need not be a literal ordinal label. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (Off Rename slots edit)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {C : Chain T h H l X}
  {Y : M → M → Prop} {r : M}


open LTF.TOP3.Command.Syntax (peak)
open Relative (Scale Look spanSize spanLe Trace)
open Env (At)
open Heredity (Rows)
variable {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}
  {w z w' z' : StateAt L (slots p d) K (S (peak d))} {q : M}


open Relative (Relation Seen through)
variable {C₀ D₀ : M → M}

open Names (beta omega holds Ok basePoint nextPoint succTest closure inductiveSet)
variable {r₀ : M}
open Heredity (Original)
variable {rank : M → M}
variable (o : Original P raw rank) (pos : lt (num 0) h)
  (book : Book J U)
  (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include o pos book g hi


theorem stepInside (l : lt (holds r j) d) (u : lt (disj (holds r i) (equal r i)) d)
    (a : Digit J w i n) (t : Loaded p w r x) (b₀ : Loaded p w j (beta (S n)))
    (old : Ok s (w.1.col (num 0)) (beta (S n)))
    (step : (Space L (slots p d) K (S (peak d))).Step (num 5) w z)
    (yes : Positive B v (holds r j) w)
    (bad : Negative B v (disj (holds r i) (equal r i)) w) : False := by
  obtain ⟨k,h⟩ := Stack.link (zero_le _) w.2.property
  obtain ⟨m,f,seen⟩ := (J.atBeta o old).mp ((book.memHere (w := w) g l h t b₀).mp yes)
  obtain ⟨y,head,tail⟩ := Frame.parts (i := 1) (j := 4) step
  rw [numeral 0] at head
  have one := afterLower (J := J) o head h t (Relative.Look.betaBelow old f) seen
  have two := a.pass o pos (Further.step (trimHigh hi) head)
  have denied := (g.disjoined hi y u).2.mp (g.advanceNeg hi u head bad)
  rcases lt_succ.mp f with lt₀|eq
  · exact geDigit o book g (disjLow u).1 one two tail denied.1 lt₀
  obtain ⟨y',time,_⟩ := Frame.parts (i := 3) (j := 1) tail
  exact neDigit o book g (disjLow u).2 one two time denied.2 eq

theorem stepOutside (l : lt (holds r j) d) (u : lt (disj (holds r i) (equal r i)) d)
    (a : Digit J w i n) (t : Loaded p w r x) (b₀ : Loaded p w j (beta (S n)))
    (old : Ok s (w.1.col (num 0)) (beta (S n)))
    (step : (Space L (slots p d) K (S (peak d))).Step (num 5) w z)
    (no : Negative B v (holds r j) w)
    (yes : Positive B v (disj (holds r i) (equal r i)) w) : False := by
  obtain ⟨k,h⟩ := Stack.link (zero_le _) w.2.property
  obtain ⟨y,b,eq⟩ := a.read h
  have left : Loaded p w i y := b
  obtain ⟨s₀,head,tail⟩ := Frame.parts (i := 1) (j := 4) step
  rw [numeral 0] at head
  rw [numeral 3,numeral 2,numeral 1] at tail
  have first : Trace L (S (num 0)) w.1.col s₀.1.col := Trace.ofStep head.1
  have rest : Trace L (S (S (S (num 1)))) s₀.1.col z.1.col := Trace.ofStep tail.1
  have hit := book.memNo (w := w) g l h t b₀ no first
  have bound := Scale.incLe (indexBound (w := w) h)
  have sm := le_trans (le_of_lt (lt_succ_self _)) bound
  have bad := J.succMissing o pos bound (lt_succ_self k) rest
    (first.keep t.ok) (first.keep left.ok) (okKeep first a.1) (okKeep first old)
    (first.retain (A := J.level (S k)) (J.low bound) left.ok (o.first.mpr a.1).1 eq) hit
  have path : Trace L (num 5) w.1.col z.1.col := Trace.ofStep step.1
  rcases (g.disjoined hi w u).1.mp yes with mem|equal
  · have h₀ := (book.memHere (w := w) g (disjLow u).1 h t left).mp mem
    exact (J.mem k).clash (x := (x,y)) (path.stop.cut (J.forbid sm))
      ⟨path.keep t.ok,path.keep left.ok⟩
      (path.retain (A := J.mem k) (J.low sm) t.ok left.ok h₀) bad.1
  have h₀ := (book.eqHere (w := w) g (disjLow u).2 h t left).mp equal
  exact (J.level (S k)).clash (x := (x,y)) (path.stop.cut (J.forbid bound))
    ⟨path.keep t.ok,path.keep left.ok⟩
    (path.retain (A := J.level (S k)) (J.low bound) t.ok left.ok h₀) bad.2

#print axioms stepInside
#print axioms stepOutside
end LTF.TOP3.Command.Age.Matrix
