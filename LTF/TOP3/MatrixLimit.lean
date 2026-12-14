import LTF.TOP3.MatrixStepBuild
import LTF.TOP3.MatrixEmpty

/-! Passing a membership challenge into the next column both
converts its witness to a digit and admits its genuine successor.
This only uses availability in the preceding column. -/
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


theorem containsFirst (base : lt (num 1) h) (l : lt (basePoint i j r) d)
    (ij : i ≠ j) (jr : j ≠ r) (a : Loaded p w i (omega M))
    (step : (Space L (slots p d) K (S (peak d))).Step (S n) w z) :
    Positive B v (basePoint i j r) z := by
  obtain ⟨u,h,t⟩ := install p w (exLow l).1 (o.first.mpr (zeroHere pos w.1.front)).1
  obtain ⟨v,path,k⟩ := h.lift step
  have law := (exLow l).2
  refine (g.existsAt hi z l).mpr ⟨v,k,(g.conjoined hi v law).1.mpr ⟨?_,?_⟩⟩
  · exact zeroEmpty o pos book g hi (conjLow law).1 jr t path
  exact g.advancePos hi (conjLow law).2 path
    (trueAtOmega o book g base (conjLow law).2 (a.stay h ij) t (zeroHere pos u.1.front))

theorem containsNext (base : lt (num 1) h) (l : lt (closure i j k r) d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (a : Loaded p w i (omega M))
    (step : (Space L (slots p d) K (S (peak d))).Step (num 8) w z) :
    Positive B v (closure i j k r) z := by
  apply Classical.byContradiction
  intro bad
  rw [numeral 7] at step
  obtain ⟨u,y,t,m,h,path,no⟩ := g.openAll hi l step bad
  obtain ⟨q,row⟩ := Shift.move m
  have old := omegaHere base w.1.front
  have sm := u.1.front.bound (zero_le _)
  rw [row.2.1] at sm
  have point := (a.shift row).stay h ij
  rw [o.step old row.1 sm,Names.omegaPush base (lt_of_le_of_lt w.1.front.start old.1) row.1]
    at point
  obtain ⟨x,b₀⟩ := readLabel p y (varLow l)
  have law := subLow l
  obtain ⟨yes,neg⟩ := (g.indicated hi y law).2.mp no
  obtain ⟨k₀,k₁⟩ := Stack.link (zero_le _) y.2.property
  have test := (book.memHere (w := y) g (argL law) k₁ b₀ point).mp yes
  obtain ⟨n,ok,eq⟩ := (J.atOmega o (omegaHere base y.1.front)).mp test
  obtain ⟨z',head,tail⟩ := Frame.parts (i := 1) (j := 6) path
  rw [numeral 0] at head
  have digit := afterLower (J := J) o head k₁ b₀ ok eq
  have tr : Trace L (S (num 0)) y.1.col z'.1.col := Trace.ofStep head.1
  have up := succ_le_of_lt (tr.forward.before (zero_le _) (zero_le _))
  have next : Ok s (z'.1.col (num 0)) (beta (S n)) :=
    ⟨tr.stop.bound (zero_le _),(Names.betaNext ok.2).1.mono up up⟩
  exact g.noBoth hi (book.leaves p d) t (argR law)
    (buildNext o pos book g hi base (argR law) ik jk jr kr (point.step head) digit next tail)
    (g.advanceNeg hi (argR law) path neg)

#print axioms containsFirst
#print axioms containsNext
end LTF.TOP3.Command.Age.Matrix
