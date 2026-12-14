import LTF.TOP3.MatrixRefute

/-! Rejection at every first gate gives the original negative
atom. The observations are widened only after the gate is fixed. -/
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
  {w z w' z' : StateAt L (slots p d) K j} {q : M}


open Relative (Relation Seen through)
variable {C₀ D₀ : M → M}

theorem widenNo {Q : Relation P r} (l : le r R) (f : Front s h (S R) C₀)
    (no : Q.deny.holds (x,y) C₀) : (Q.weaken l).deny.holds (x,y) C₀ :=
  fun _ row low yes => no _ row ((f.map low).bound (Scale.incLe l)) yes

variable (book : Book J U)
  (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
include book g

theorem Book.denyMem (l : lt (LTF.H.pack 1 [x,y]) d)
    (link : Link (S (num 0)) j w.2.val q)
    (a : Loaded p w x u) (m : Loaded p w y i)
    (bad : ∀ k, Gate K (num 0) q k → (J.mem k).deny.holds (u,i) w.1.col) :
    Negative B v (LTF.H.pack 1 [x,y]) w := by
  apply denyAtom (w := w) g l (notNode (by decide : 1 < 2) _ _) J.high link a m
  intro k gate
  have low := Stack.liveZero.mp gate.live
  have sm := le_trans low (le_of_lt (lt_succ_self _))
  exact ⟨_,book.memRep p low d x y,
    widenNo (Q := J.mem k) (spanLe sm) (w.1.front.cut (succ_le_of_lt J.high)) (bad k gate)⟩

theorem Book.denyEq (l : lt (equal x y) d)
    (link : Link (S (num 0)) j w.2.val q)
    (a : Loaded p w x u) (m : Loaded p w y i)
    (bad : ∀ k, Gate K (num 0) q k → (J.level (S k)).deny.holds (u,i) w.1.col) :
    Negative B v (equal x y) w := by
  apply denyAtom (w := w) g l (notNode (by decide : 0 < 2) _ _) J.high link a m
  intro k gate
  have low := Stack.liveZero.mp gate.live
  exact ⟨_,book.eqRep p low d x y,
    widenNo (Q := J.level (S k)) (spanLe (Scale.incLe low))
      (w.1.front.cut (succ_le_of_lt J.high)) (bad k gate)⟩

#print axioms Book.denyMem
#print axioms Book.denyEq
end LTF.TOP3.Command.Age.Matrix