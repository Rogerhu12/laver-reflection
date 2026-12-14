import LTF.TOP3.MatrixSigns

/-! Replacement can compare two assignments at a fixed stack age.
Equality spends five positions and membership spends four. -/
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

variable {t₁ : StateAt L (Env.slots p d) K j}

theorem replaceEq (book : Book J U)
    (g : Lines L (Env.edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
    (hi : le (add (spanSize (S K)) (S (S (Syntax.peak d)))) H)
    (l : lt (equal i r) d) (link : Link (num 0) j w.2.val k)
    (tm : w.1.time = z.1.time) (col : w.1.col = z.1.col) (age : w.2 = z.2)
    (eq : ∀ n a b₁, At d b w.1.arg n a → At d b z.1.arg n b₁ →
      (J.level (S k)).holds (a,b₁) w.1.col)
    (step : (Space L (Env.slots p d) K j).Step (num 5) w t₁)
    (yes : Positive B v (equal i r) w)
    (no : Negative B v (equal i r) z) : False := by
  have first : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  have next : Env.Good P d b (z.1.col (num 0)) z.1.arg := z.1.valid
  have sm : lt i d := lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) l
  have low : lt r d := lt_trans (lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)) l
  obtain ⟨a,u⟩ := first.get sm
  obtain ⟨b',v⟩ := first.get low
  obtain ⟨c,h⟩ := next.get sm
  obtain ⟨d',m⟩ := next.get low
  have both := (book.eqHere (w := w) g l link u v).mp yes
  have l' : Index z k := by unfold Index; rw [← age]; exact link
  have f := Scale.incLe (indexBound (w := w) link)
  have st := first.ok u
  have ed := first.ok v
  have x := next.ok h
  have y := next.ok m
  rw [← col] at x y
  have paid : Trace L (add (S (num 0)) (num 4)) w.1.col t₁.1.col := by
    rw [← numeral 0,← num_add]
    exact Trace.ofStep step.1
  obtain ⟨D,left,right⟩ := paid.split st
  have blind : Trace L (S (num 0)) z.1.col D := by rw [← col]; exact left
  have denied := book.eqNo (w := z) g l l' h m no blind
  exact J.replaceEq f right (left.keep st) (left.keep ed) (left.keep x) (left.keep y)
    (left.retain (A := J.level (S k)) (J.low f) st x (eq i a c u h))
    (left.retain (A := J.level (S k)) (J.low f) ed y (eq r b' d' v m))
    (left.retain (A := J.level (S k)) (J.low f) st ed both) denied

theorem replaceMem (book : Book J U)
    (g : Lines L (Env.edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
    (hi : le (add (spanSize (S K)) (S (S (Syntax.peak d)))) H)
    (l : lt (LTF.H.pack 1 [i,r]) d) (link : Link (num 0) j w.2.val k)
    (tm : w.1.time = z.1.time) (col : w.1.col = z.1.col) (age : w.2 = z.2)
    (eq : ∀ n a b₁, At d b w.1.arg n a → At d b z.1.arg n b₁ →
      (J.level (S k)).holds (a,b₁) w.1.col)
    (step : (Space L (Env.slots p d) K j).Step (num 4) w t₁)
    (yes : Positive B v (LTF.H.pack 1 [i,r]) w)
    (no : Negative B v (LTF.H.pack 1 [i,r]) z) : False := by
  have first : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  have next : Env.Good P d b (z.1.col (num 0)) z.1.arg := z.1.valid
  have sm : lt i d := lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) l
  have low : lt r d := lt_trans (lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)) l
  obtain ⟨a,u⟩ := first.get sm
  obtain ⟨b',v⟩ := first.get low
  obtain ⟨c,h⟩ := next.get sm
  obtain ⟨d',m⟩ := next.get low
  have both := (book.memHere (w := w) g l link u v).mp yes
  have l' : Index z k := by unfold Index; rw [← age]; exact link
  have f := Scale.incLe (indexBound (w := w) link)
  have small := le_trans (indexBound (w := w) link) (le_of_lt (lt_succ_self _))
  have st := first.ok u
  have ed := first.ok v
  have x := next.ok h
  have y := next.ok m
  rw [← col] at x y
  have paid : Trace L (add (S (num 0)) (num 3)) w.1.col t₁.1.col := by
    rw [← numeral 0,← num_add]
    exact Trace.ofStep step.1
  obtain ⟨D,left,right⟩ := paid.split st
  have blind : Trace L (S (num 0)) z.1.col D := by rw [← col]; exact left
  have denied := book.memNo (w := z) g l l' h m no blind
  rw [numeral 2,numeral 1,numeral 0] at right
  exact J.replaceMem f (lt_succ_self _) right (left.keep st) (left.keep ed) (left.keep x) (left.keep y)
    (left.retain (A := J.level (S k)) (J.low f) st x (eq i a c u h))
    (left.retain (A := J.level (S k)) (J.low f) ed y (eq r b' d' v m))
    (left.retain (A := J.mem k) (J.low small) st ed both) denied

#print axioms replaceEq
#print axioms replaceMem
end LTF.TOP3.Command.Age.Matrix
