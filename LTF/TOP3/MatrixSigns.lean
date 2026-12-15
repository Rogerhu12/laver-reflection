import LTF.TOP3.MatrixIndex

/-! Read the original internal equality and membership labels
using their common zeroth age. The negative reading is projected
back to the smaller observation height after one transition. -/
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

variable (g : Book J U)
  (f : Lines L (Env.edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
include g f

theorem Book.eqHere (l : lt (equal x y) d) (a : Index w k)
    (h : At d b w.1.arg x u) (t : At d b w.1.arg y i) :
    Positive B v (equal x y) w ↔ (J.level (S k)).holds (u,i) w.1.col :=
  positiveAt (Q := (J.level (S k)).weaken (spanLe (Scale.incLe (indexBound a))))
    f l (notNode (by decide : 0 < 2) _ _) J.high a
    (g.eqRep p (indexBound a) d x y) h t

theorem Book.memHere (l : lt (LTF.H.pack 1 [x,y]) d) (a : Index w k)
    (h : At d b w.1.arg x u) (t : At d b w.1.arg y i) :
    Positive B v (LTF.H.pack 1 [x,y]) w ↔ (J.mem k).holds (u,i) w.1.col :=
  positiveAt (Q := (J.mem k).weaken (spanLe (le_trans (indexBound a) (le_of_lt (lt_succ_self _)))))
    f l (notNode (by decide : 1 < 2) _ _) J.high a
    (g.memRep p (indexBound a) d x y) h t

theorem Book.eqNo (l : lt (equal x y) d) (a : Index w k)
    (h : At d b w.1.arg x u) (t : At d b w.1.arg y i)
    (no : Negative B v (equal x y) w) (step : Trace L (S n) w.1.col D) :
    (J.level (S k)).deny.holds (u,i) D := by
  have o : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  exact narrowNo (Q := J.level (S k)) (spanLe (Scale.incLe (indexBound a))) J.high step
    (o.ok h) (o.ok t) (negativeAt f l (notNode (by decide : 0 < 2) _ _) J.high a
      (g.eqRep p (indexBound a) d x y) h t no)

theorem Book.memNo (l : lt (LTF.H.pack 1 [x,y]) d) (a : Index w k)
    (h : At d b w.1.arg x u) (t : At d b w.1.arg y i)
    (no : Negative B v (LTF.H.pack 1 [x,y]) w) (step : Trace L (S n) w.1.col D) :
    (J.mem k).deny.holds (u,i) D := by
  have o : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  have low := le_trans (indexBound a) (le_of_lt (lt_succ_self _))
  exact narrowNo (Q := J.mem k) (spanLe low) J.high step
    (o.ok h) (o.ok t) (negativeAt f l (notNode (by decide : 1 < 2) _ _) J.high a
      (g.memRep p (indexBound a) d x y) h t no)

#print axioms Book.eqHere
#print axioms Book.memHere
#print axioms Book.eqNo
#print axioms Book.memNo
end LTF.TOP3.Command.Age.Matrix
