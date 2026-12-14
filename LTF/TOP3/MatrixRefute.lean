import LTF.TOP3.MatrixLabels
import LTF.TOP3.MatrixRefl
import LTF.TOP3.MatrixDrop

/-! A negative atomic sign can be read at any permitted first
gate. Conversely, it suffices to refute each of the permitted
comparisons on the original column. -/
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

theorem denyAtom (g : Lines L (edit p d) atom K R B v d)
    (l : lt c d) (t : ¬ Height.Nonleaf c) (high : lt R H)
    (link : Link (S (num 0)) j w.2.val q)
    (a : Loaded p w x u) (m : Loaded p w y i)
    (bad : ∀ k, Gate K (num 0) q k →
      ∃ Q : Relation P R, Rep L (query p d x y Q) (atom c k) ∧
        Q.deny.holds (u,i) w.1.col) :
    Negative B v c w := by
  apply (g.atomic w l (leafWide high t) t).2.mpr
  apply (shownAt (w := w) link).mpr
  obtain ⟨r,row,col⟩ := w.1.src
  refine ⟨r,row,col,?_⟩
  intro k gate
  obtain ⟨Q,read,no⟩ := bad k gate
  have width := succ_le_of_lt high
  rw [add_zero]
  exact ((read.deny width).test width w.1 row col).mpr
    ((queryNo (p := p) (Q := Q) (w.1.front.cut width) w.1.valid a m).mpr no)

variable (book : Book J U)
  (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
include book g

theorem Book.eqGateNo (l : lt (equal x y) d)
    (link : Link (S (num 0)) j w.2.val q) (gate : Gate K (num 0) q k)
    (a : Loaded p w x u) (m : Loaded p w y i)
    (no : Negative B v (equal x y) w) (step : Trace L (S n) w.1.col D₀) :
    (J.level (S k)).deny.holds (u,i) D₀ := by
  have low := Stack.liveZero.mp gate.live
  exact narrowNo (Q := J.level (S k)) (spanLe (Scale.incLe low)) J.high step
    a.ok m.ok (negativeGate (w := w) g l (notNode (by decide : 0 < 2) _ _) J.high
      link gate (book.eqRep p low d x y) a m no)

theorem Book.memGateNo (l : lt (LTF.H.pack 1 [x,y]) d)
    (link : Link (S (num 0)) j w.2.val q) (gate : Gate K (num 0) q k)
    (a : Loaded p w x u) (m : Loaded p w y i)
    (no : Negative B v (LTF.H.pack 1 [x,y]) w) (step : Trace L (S n) w.1.col D₀) :
    (J.mem k).deny.holds (u,i) D₀ := by
  have low := Stack.liveZero.mp gate.live
  have sm := le_trans low (le_of_lt (lt_succ_self _))
  exact narrowNo (Q := J.mem k) (spanLe sm) J.high step
    a.ok m.ok (negativeGate (w := w) g l (notNode (by decide : 1 < 2) _ _) J.high
      link gate (book.memRep p low d x y) a m no)

#print axioms denyAtom
#print axioms Book.eqGateNo
#print axioms Book.memGateNo
end LTF.TOP3.Command.Age.Matrix