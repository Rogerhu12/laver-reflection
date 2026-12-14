import LTF.TOP3.MatrixInstance
import LTF.TOP3.MatrixAtomic

/-! Pointwise reflexivity uses the comparison at the actual
innermost guard of the same whole state. -/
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
open Relative (Scale Look spanSize)
open Heredity (Rows)
variable {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}
  {w z w' : StateAt L (slots p d) K (S (peak d))}


theorem sight {P' : Slots T h M} {w : StateAt L P' K j} (low : le r H) :
    Relative.Seen L r w.1.col := by
  obtain ⟨q,m,a⟩ := w.1.src
  exact ⟨w.1.time,q,w.1.bound,m,a,(w.1.active low m a).2.2.1⟩

theorem namesLow (h : lt (equal x y) d) : lt x d ∧ lt y d :=
  ⟨lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) h,
    lt_trans (lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)) h⟩

theorem Book.leaves (book : Book J U) (p : Env.Finite P b) (d : M) :
    Leaves L (slots p d) (atomAt L raw U d b) K (spanSize (S K)) d :=
  fun c _ _ => book.keeps p c d

theorem reflexiveAt (book : Book J U)
    (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
    (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (w : StateAt L (slots p d) K (S (peak d))) (low : lt (equal x x) d) :
    ¬ Negative B v (equal x x) w := by
  have t : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  obtain ⟨u,a⟩ := t.get (namesLow low).1
  obtain ⟨k,e⟩ := Stack.link (zero_le _) w.2.property
  have q := Scale.incLe (indexBound (w := w) e)
  have yes := (book.eqHere (w := w) g low e a a).mpr
    (J.refl q (sight (w := w) (J.low q)) (t.ok a))
  exact g.noBoth hi (book.leaves p d) w low yes

#print axioms reflexiveAt
end LTF.TOP3.Command.Age.Matrix