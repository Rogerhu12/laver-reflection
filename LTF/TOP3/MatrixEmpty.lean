import LTF.TOP3.MatrixBaseTest
import LTF.TOP3.MatrixNonlogical
import LTF.TOP3.NameEmpty

/-! The zero ordinal is available at every image. Emptiness
takes a single step, including installation of that witness. -/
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

open Names (beta omega holds)
open Heredity (Original)
variable {rank : M → M}
variable (o : Original P raw rank) (pos : lt (num 0) h)
  (book : Book J U)
  (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include o pos book g hi


open LTF.I.References LTF.B.HeadCheck

theorem zeroEmpty (l : lt (quant r (opposite (holds r i))) d)
    (ne : i ≠ r) (a : Loaded p w i (beta (num 0)))
    (path : (Space L (slots p d) K (S (peak d))).Step (S n) w z) :
    Positive B v (quant r (opposite (holds r i))) z := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨u,y,t,m,k,_,hit⟩ := g.openAll hi l path bad
  obtain ⟨j,row⟩ := Shift.move m
  have old := zeroHere pos w.1.front
  have sm := u.1.front.bound (zero_le _)
  rw [row.2.1] at sm
  have left := (a.shift row).stay k ne
  rw [o.step old row.1 sm,Names.betaPush pos (lt_of_le_of_lt w.1.front.start old.1) row.1] at left
  obtain ⟨x,read⟩ := readLabel p y (varLow l)
  obtain ⟨n,link⟩ := Stack.link (zero_le _) y.2.property
  have yes := (g.negAt hi y (subLow l)).2.mp hit
  obtain ⟨q,edge,_⟩ := (book.memHere (w := y) g (insideNeg (subLow l)) link read left).mp yes
  obtain ⟨j,lt₀,_⟩ := (Relative.Look.betaEdge o (zeroHere pos y.1.front)).mp edge
  exact not_lt_zero j lt₀

theorem emptyCost (l : lt (existsC i (quant r (opposite (holds r i)))) d) (ne : i ≠ r) :
    Cost L p K (S (peak d)) d B v (num 1) (existsC i (quant r (opposite (holds r i)))) := by
  intro w z path no
  obtain ⟨y,u,a⟩ := install p w (exLow l).1 (o.first.mpr (zeroHere pos w.1.front)).1
  obtain ⟨t,step,upd⟩ := u.lift path
  apply g.existsFails hi z (book.leaves p d) l (g.advanceNeg hi l path no) upd
  rw [numeral 0] at step
  exact zeroEmpty o pos book g hi (exLow l).2 ne a step

theorem emptyPaid (l : lt c d)
    (f : Runs (LTF.B.Raw.ZACode.fixed .empty) (pair u c) (num 1)) :
    RateCost L p K (S (peak d)) d B v (stages d) c := by
  have label : c = existsC (num 0) (quant (num 7) (opposite (holds (num 7) (num 0)))) :=
    (ZF.literal .empty f).2.trans H6.Literal.emptyLabelCode
  rw [label] at l ⊢
  have ne : (num 0 : M) ≠ num 7 := fun h => (by decide : (0 : Nat) ≠ 7) (num_inj.mp h)
  refine rateWeaken (n := num 1) ⟨l,?_⟩ ?_
  · intro w z path no
    exact emptyCost o pos book g hi l ne w z path no
  exact le_trans (le_of_lt (num_lt.mpr (by decide : 1 < 5)))
    (le_trans (widthBase (S (add (peak d) (peak d)))) (widthFits _))

#print axioms zeroEmpty
#print axioms emptyPaid
end LTF.TOP3.Command.Age.Matrix
