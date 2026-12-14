import LTF.TOP3.MatrixWitness
import LTF.TOP3.MatrixAbstraction

/-! The first gate is queried on the negative equality itself.
The full stack stays fixed when the distinguishing element is
installed. No descent to a smaller live stack is needed. -/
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

variable (book : Book J U)
  (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include book g hi


theorem equalityFromProbe (l : lt (arrow (probe x y i) (equal x y)) d)
    (nx : x ≠ i) (ny : y ≠ i) (a : Loaded p w x u) (m : Loaded p w y r)
    (path : Trace L (num 4) w.1.col D₀)
    (no : Negative B v (arrow (probe x y i) (equal x y)) w) : False := by
  obtain ⟨yes,neg⟩ := (g.indicated hi w l).2.mp no
  obtain ⟨t,k,f,gate,lim⟩ := floor (R := spanSize (S K)) w
  have tr : Trace L (S (num 3)) w.1.col D₀ := by rw [← numeral 3]; exact path
  have failed := book.eqGateNo (w := w) g (argR l) f gate a m neg tr
  obtain ⟨j,D,row,e,out⟩ := distinguish J (Stack.liveZero.mp gate.live) path a.ok m.ok failed
  have q := le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) (spanSize (S K))) hi
  obtain ⟨z,src,col,age,move⟩ := follow q w row e
  have link : Link (S (num 0)) (S (peak d)) z.2.val t := by rw [age]; exact f
  rw [← col] at out
  have missed := probeFails book g hi (argL l) nx ny (move _ _ a) (move _ _ m) link
    (fun n h => lim z src t n link h) out
  exact g.noBoth hi (book.leaves p d) z (argL l) (g.forwardPos hi (argL l) src yes) missed

def extFormula (x y i : M) :=
  quant x (quant y (arrow (probe x y i) (equal x y)))

theorem extCost (l : lt (extFormula x y i) d) (xy : x ≠ y) (nx : x ≠ i) (ny : y ≠ i) :
    Cost L p K (S (peak d)) d B v (num 4) (extFormula x y i) := by
  intro w z path no
  obtain ⟨w₀,k,tail⟩ := (g.allAt hi w l).mp no
  obtain ⟨a,left⟩ := readLabel p w₀ (varLow l)
  obtain ⟨z₀,path₀,_⟩ := k.lift path
  obtain ⟨w₁,h,bad⟩ := (g.allAt hi w₀ (subLow l)).mp tail
  obtain ⟨b,right⟩ := readLabel p w₁ (varLow (subLow l))
  obtain ⟨z₁,path₁,_⟩ := h.lift path₀
  exact equalityFromProbe book g hi (subLow (subLow l)) nx ny (left.stay h xy) right
    (Trace.ofStep path₁.1) bad

#print axioms equalityFromProbe
#print axioms extCost
end LTF.TOP3.Command.Age.Matrix
