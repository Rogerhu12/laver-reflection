import LTF.TOP2.BranchMatrixExt
import LTF.TOP2.BranchQuantifier

/-!
# Comparing an equality at the membership index

With a step left the first guard still has a nonempty interval.
Its bottom is strictly below the current observation index. Thus a
negative equality at that guard contradicts even equality at the
membership index, without using another physical transition.
-/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale Look spanSize spanLe)
open Heredity (Rows)
open Syntax (peak)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r i j k x y m u v d B K a c R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {raw : M → M → M → Prop} {E : Rows P raw} {A : Look P raw}
  {J : Scale L E A (S K)} {p : Env.Finite P m} {U : M → M → Prop}
  {b : Dial K}

theorem margin {w z : StateAt L P K (S (peak d))}
    (step : (Space L P K (S (peak d))).Step (S n) w z) :
    ∃ a : Dial K, Face w a ∧ lt a.bound a.base.val := by
  have high : le (S (num 0)) (S (peak d)) := Scale.incLe (zero_le _)
  obtain ⟨a,f⟩ := face w high
  obtain ⟨b,g⟩ := face z high
  have e := (Stack.ordered K (S (peak d))).walk (n := S n) (x := w.2) (y := z.2) step.2
  have mono := Stack.pushZero.mp (f.index.push g.index w.2.property z.2.property e)
  exact ⟨a,f,lt_of_lt_of_le (f.grows g step) (le_trans (bound_le b) mono)⟩

theorem Book.guardEq {w : StateAt L (Env.slots p d) K j}
    (book : Book J U)
    (g : Lines L (Env.edit p d) (atomAt L raw U d m) K (spanSize (S K)) B v d)
    (l : lt (equal x y) d) (f : Face w b) (room : lt b.bound b.base.val)
    (r : Env.At d m w.1.arg x a) (t : Env.At d m w.1.arg y c)
    (yes : (J.level b.base.val).holds (a,c) w.1.col)
    (no : Negative B v (equal x y) w) : False := by
  have test := (firstTest b b.bound).mpr ⟨bound_le b,le_refl _⟩
  have q := le_trans (bound_le b) b.base.property
  have low := Scale.under b.base
  have good : Env.Good P d m (w.1.col (num 0)) w.1.arg := w.1.valid
  have cut := J.restrict low (succ_le_of_lt room) (sight (w := w) (J.low low))
    (good.ok r) (good.ok t) yes
  let Q := (J.level (S b.bound)).weaken (spanLe (Scale.incLe q))
  exact Q.clash (x := (a,c)) (w.1.front.cut (succ_le_of_lt J.high))
    ⟨good.ok r,good.ok t⟩ cut (negativeGate (w := w) g l (notNode (by decide : 0 < 2) _ _)
      J.high f test (book.eqRep p q d x y) r t no)

variable {atom : M → M → M → Prop} {e : Edit P}
  (g : Lines L e atom K R B v d) (hi : le (add R (S (S (peak d)))) H)
  (w : StateAt L P K (S (peak d)))
include g hi

theorem Lines.failedIff (lo : lt (iffC x y) d) (bad : Negative B v (iffC x y) w) :
    Positive B v x w ∧ Negative B v y w ∨
    Positive B v y w ∧ Negative B v x w := by
  have a := insideNeg lo
  have p := (g.flipped w lo (wideOf hi lo)).2.mp bad
  rcases (g.indicated hi w a).1.mp p with n|n
  · exact .inl ((g.indicated hi w (argL a)).2.mp n)
  exact .inr ((g.indicated hi w (conjLow lo).2).2.mp
    ((g.flipped w (argR a) (wideOf hi (argR a))).1.mp n))

theorem Lines.disjunction (lo : lt (disj x y) d) :
    (Positive B v (disj x y) w ↔ Positive B v x w ∨ Positive B v y w) ∧
    (Negative B v (disj x y) w ↔ Negative B v x w ∧ Negative B v y w) := by
  have p := g.indicated hi w lo
  have q := g.flipped w (argL lo) (wideOf hi (argL lo))
  exact ⟨p.1.trans (or_congr q.2 Iff.rfl),p.2.trans (and_congr q.1 Iff.rfl)⟩

#print axioms margin
#print axioms Book.guardEq
#print axioms Lines.failedIff
#print axioms Lines.disjunction
end LTF.TOP3.Command.Age.Matrix