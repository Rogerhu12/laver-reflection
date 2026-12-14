import LTF.TOP3.MatrixAbstraction
import LTF.TOP3.MatrixRefute
import LTF.TOP3.NameDouble

/-! A pair is read at the membership index k. Equality is read at
S k. One step decreases k and lets the same comparison serve
the positive equality at the endpoint. -/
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


open Names (holds pairBody pairCode)
variable {r₀ : M}


def PairAt (J : Scale L E A (S K)) (k : M) (D : M → M) (x y u : M) :=
  ∀ t, P.ok (D (num 0)) t →
    ((J.mem k).holds (t,u) D ↔ (J.level k).holds (t,x) D ∨ (J.level k).holds (t,y) D)

variable (book : Book J U)
  (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include book g hi


omit hi in
theorem afterIndex (l : lt (equal i j) d)
    (a : Loaded p w i x) (f : Loaded p w j y) (k₀ : Index w k)
    (test : (J.level k).holds (x,y) w.1.col)
    (step : (Space L (slots p d) K (S (peak d))).Step (S n) w z) :
    Positive B v (equal i j) z := by
  obtain ⟨m,k₁⟩ := Stack.link (zero_le _) z.2.property
  have less := Index.drop (w := w) (z := z) k₀ k₁ step
  have low := le_trans (indexBound (w := w) k₀) (le_of_lt (lt_succ_self _))
  have path := Trace.ofStep (u := w.1) (v := z.1) (n := S n) step.1
  apply (book.eqHere (w := z) g l k₁ (a.step step) (f.step step)).mpr
  exact J.restrict low (succ_le_of_lt less) (path.ends (J.low low))
    (path.keep a.ok) (path.keep f.ok) (path.retain (A := J.level k) (J.low low) a.ok f.ok test)

omit hi in
theorem beforeIndex (l : lt (equal i j) d) (a : Loaded p w i x) (f : Loaded p w j y)
    (k₀ : Index w k) (test : Positive B v (equal i j) w) :
    (J.level k).holds (x,y) w.1.col := by
  have low := Scale.incLe (indexBound (w := w) k₀)
  exact J.restrict low (le_of_lt (lt_succ_self _)) (sight (w := w) (J.low low)) a.ok f.ok
    ((book.eqHere (w := w) g l k₀ a f).mp test)

theorem pairClash (l : lt (pairBody i j r r₀) d)
    (a : Loaded p w i x) (f : Loaded p w j y) (b₀ : Loaded p w r u)
    (k₀ : Index w k) (read : PairAt J k w.1.col x y u)
    (step : (Space L (slots p d) K (S (peak d))).Step (S n) w z)
    (no : Negative B v (pairBody i j r r₀) w) : False := by
  have law := iffLow l
  have d₀ := disjLow law.2
  obtain ⟨t,entry⟩ := readLabel p w (Names.lhs (j := 1) r law.1)
  have edge := (book.memHere (w := w) g law.1 k₀ entry b₀).trans (read t entry.ok)
  rcases (g.iffParts hi w l).2.mp no with ⟨mem,bad⟩|⟨yes,miss⟩
  · refine g.noBoth hi (book.leaves p d) z law.2 ?_ (g.advanceNeg hi law.2 step bad)
    apply (g.disjoined hi z law.2).1.mpr
    exact (edge.mp mem).imp (fun q => afterIndex book g d₀.1 entry a k₀ q step)
      (fun q => afterIndex book g d₀.2 entry f k₀ q step)
  refine g.noBoth hi (book.leaves p d) w law.1 ?_ miss
  apply edge.mpr
  exact ((g.disjoined hi w law.2).1.mp yes).imp
    (beforeIndex book g d₀.1 entry a k₀) (beforeIndex book g d₀.2 entry f k₀)

#print axioms afterIndex
#print axioms pairClash
end LTF.TOP3.Command.Age.Matrix
