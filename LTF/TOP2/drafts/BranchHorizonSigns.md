import LTF.TOP2.BranchHorizonPicked
import LTF.TOP3.MatrixRefl

/-!
# Reading signs from the new book

Both signs use the same original stack index and command number.
The table is shared across all admitted assignments.
-/
namespace LTF.TOP3.Command.Age.Matrix.Enriched
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y a b u v c d K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}


open Relative (Relation Scale Look spanSize spanLe)
open Relative.Horizon (Seed Ladder)
open Relative.Assembly (Reads Member)
open Env (At)
open Env.Binary (entry)
open Heredity (Rows)
variable {raw : M → M → M → Prop} {E : Rows P raw} {F : Seed L P}
  {J : Ladder L E F (S K)} {p : Env.Finite P b} {X : M}
  {B : M} {C D : M → M} {w z : StateAt L (Env.slots p d) K j}


open Relative (Trace)
open Env (slots edit)

theorem Book.leaves (book : Book J U) (p : Env.Finite P b) (d : M) :
    Leaves L (slots p d) (atomAt L raw U d b) K (spanSize (S K)) d :=
  fun c _ _ => book.keeps p c d

theorem Book.eqRep (book : Book J U) (p : Env.Finite P b) (l : le k K) (d x y : M) :
    Rep L (query p d x y ((J.level (S k)).weaken (spanLe (Scale.incLe l))))
      (atomAt L raw U d b (equal x y) k) := by
  have t := (inspectRep p d x y 0 (book.read _ (Scale.incLe l))).weaken
    (spanLe (Scale.incLe l)) (le_of_lt J.high)
  intro i j z a
  refine Iff.trans ?_ (t a)
  exact or_iff_left (Env.Binary.miss (by decide : (1 : Nat) ≠ 0))

theorem Book.memRep (book : Book J U) (p : Env.Finite P b) (l : le k K) (d x y : M) :
    Rep L (query p d x y ((J.mem k).weaken (spanLe (le_trans l (le_of_lt (lt_succ_self _))))))
      (atomAt L raw U d b (LTF.H.pack 1 [x,y]) k) := by
  have q := le_trans l (le_of_lt (lt_succ_self _))
  have t := (inspectRep p d x y 1 ((book.read _ q).member E)).weaken
    (spanLe q) (le_of_lt J.high)
  intro i j z a
  refine Iff.trans ?_ (t a)
  exact or_iff_right (Env.Binary.miss (by decide : (0 : Nat) ≠ 1))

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

#print axioms Book.memHere
#print axioms Book.eqNo
end LTF.TOP3.Command.Age.Matrix.Enriched
