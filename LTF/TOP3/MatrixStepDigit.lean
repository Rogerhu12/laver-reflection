import LTF.TOP3.MatrixBaseTest

/-! Membership uses the comparison index one below equality.
After a nonempty step the lower index suffices for a full digit. -/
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
  {C D : M → M} {Q : Relation P r} {t₀ : M}

open Names (beta Ok Depth)
open Heredity (Original)
variable {rank : M → M}

open Syntax (peak)
open Names (omega holds succTest containsZero closedSucc naturalBody)
open Env (slots edit)
open Relative (Seen)
variable {w z w' z' : StateAt L (slots p d) K (S (peak d))}
  {g a₀ a₁ i₀ i₁ i₂ i₃ : M}


theorem afterLower {w z : StateAt L (slots p d) K j}
    (o : Original P raw rank)
    (step : (Space L (slots p d) K j).Step (S r) w z)
    (e : Index w k) (a : Loaded p w i x) (b : Ok s (w.1.col (num 0)) (beta n))
    (yes : (J.level k).holds (x,beta n) w.1.col) :
    Digit J z i n := by
  obtain ⟨m,t⟩ := Stack.link (zero_le _) z.2.property
  have q := le_trans (indexBound e) (le_of_lt (lt_succ_self _))
  have path : Trace L (S r) w.1.col z.1.col := Trace.ofStep step.1
  have g := (o.first.mpr b).1
  exact ⟨okKeep path b,m,x,t,a.step step,
    J.restrict q (succ_le_of_lt (Index.drop e t step)) (path.ends (J.low q))
      (path.keep a.ok) (path.keep g) (path.retain (A := J.level k) (J.low q) a.ok g yes)⟩

theorem digitAtOmega (o : Original P raw rank) (base : lt (num 1) h)
    (book : Book J U)
    (f : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
    (l : lt (holds i j) d)
    (a : Loaded p w i x) (t : Loaded p w j (omega M))
    (yes : Positive B v (holds i j) w)
    (step : (Space L (slots p d) K (S (peak d))).Step (S r) w z) :
    ∃ n, Digit J z i n := by
  obtain ⟨k,e⟩ := Stack.link (zero_le _) w.2.property
  have hit := (book.memHere (w := w) f l e a t).mp yes
  obtain ⟨n,ok,eq⟩ := (J.atOmega o (omegaHere base w.1.front)).mp hit
  exact ⟨n,afterLower o step e a ok eq⟩

#print axioms afterLower
#print axioms digitAtOmega
end LTF.TOP3.Command.Age.Matrix
