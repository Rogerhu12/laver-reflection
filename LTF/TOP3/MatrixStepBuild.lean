import LTF.TOP3.MatrixStepTest

/-! The successor is a genuine ordinal name. Every assignment
move preserves that name, even when the predecessor is given by
a different, equivalent label. -/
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


theorem successorAll (l : lt (quant r (succTest i j r)) d)
    (ir : i ≠ r) (jr : j ≠ r)
    (a : Digit J w i n) (b₀ : Loaded p w j (beta (S n)))
    (old : Ok s (w.1.col (num 0)) (beta (S n)))
    (step : (Space L (slots p d) K (S (peak d))).Step (num 6) w z) :
    Positive B v (quant r (succTest i j r)) z := by
  apply Classical.byContradiction
  intro bad
  rw [numeral 5] at step
  obtain ⟨u,y,t,m,h,path,no⟩ := g.openAll hi l step bad
  have one := (a.pass o pos (Further.move (trimHigh hi) m)).stay h ir
  obtain ⟨q,row⟩ := Shift.move m
  have sm := u.1.front.bound (zero_le _)
  rw [row.2.1] at sm
  have two := (b₀.shift row).stay h jr
  rw [o.step old row.1 sm,Names.betaPush pos (lt_of_le_of_lt w.1.front.start old.1) row.1] at two
  have next : Ok s (y.1.col (num 0)) (beta (S n)) := by
    rw [← h.1.2.1,row.2.1]
    have ge := T.act_ge (le_of_lt old.1) q
    exact ⟨sm,old.2.mono ge ge⟩
  obtain ⟨x,item⟩ := readLabel p y (varLow l)
  have parts := iffLow (subLow l)
  rcases (g.iffParts hi y (subLow l)).2.mp no with ⟨mem,miss⟩|⟨yes,neg⟩
  · exact stepInside o pos book g hi parts.1 parts.2 one item two next path mem miss
  exact stepOutside o pos book g hi parts.1 parts.2 one item two next path neg yes

omit pos hi in
theorem trueAtOmega (base : lt (num 1) h) (l : lt (holds j i) d)
    (a : Loaded p w i (omega M)) (b₀ : Loaded p w j (beta n))
    (old : Ok s (w.1.col (num 0)) (beta n)) : Positive B v (holds j i) w :=
  book.rawAt g l b₀ a ((o.entry (omegaHere base w.1.front) _).mpr
    ⟨old,Names.memOmega.mpr ⟨n,rfl⟩⟩)

theorem buildNext (base : lt (num 1) h) (l : lt (nextPoint i j k r) d)
    (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (a : Loaded p w i (omega M)) (m : Digit J w j n)
    (old : Ok s (w.1.col (num 0)) (beta (S n)))
    (step : (Space L (slots p d) K (S (peak d))).Step (num 6) w z) :
    Positive B v (nextPoint i j k r) z := by
  obtain ⟨y,h,read⟩ := install p w (exLow l).1 (o.first.mpr old).1
  obtain ⟨t,path,k'⟩ := h.lift step
  have actual : Ok s (y.1.col (num 0)) (beta (S n)) := by rwa [← h.1.2.1]
  have law := (exLow l).2
  refine (g.existsAt hi z l).mpr ⟨t,k',(g.conjoined hi t law).1.mpr ⟨?_,?_⟩⟩
  · exact successorAll o pos book g hi (conjLow law).1 jr kr (m.stay h jk) read actual path
  exact g.advancePos hi (conjLow law).2 path
    (trueAtOmega o book g base (conjLow law).2 (a.stay h ik) read actual)

#print axioms successorAll
#print axioms buildNext
end LTF.TOP3.Command.Age.Matrix
