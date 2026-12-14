import LTF.TOP3.MatrixOmega
import LTF.TOP3.MatrixRecall

/-! The naturalness clause in the actual translation gives a digit
after a common extension. The bound is independent of the label,
of its representative and of the number represented. -/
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


variable (o : Original P raw rank) (book : Book J U)
  (f : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include o book f hi

theorem naturalRead (base : lt (num 1) h)
    (l : lt (quant i (naturalBody x i j k r)) d)
    (xi : x ≠ i) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (yes : Positive B v (quant i (naturalBody x i j k r)) w)
    (step : (Space L (slots p d) K (S (peak d))).Step
      (S (S (S (S (S (S (S (S (S n))))))))) w z) :
    ∃ w' z' m, Further (spanSize (S K)) w w' ∧
      (Space L (slots p d) K (S (peak d))).Step n w' z' ∧ Digit J w' x m := by
  have pos := lt_trans zero_lt_one base
  obtain ⟨u,t,a⟩ := install p w (varLow l) (o.first.mpr (omegaHere base w.1.front)).1
  obtain ⟨v',path,ending⟩ := t.lift step
  have body := subLow l
  unfold naturalBody at body
  have zero := omegaSeed o pos book f hi base (argL body) ij jr a path
  have next := omegaClosure o pos book f hi base (argL (argR body)) ij ik jk jr kr a path
  have h : ¬ Negative B v (holds x i) v' := by
    intro bad
    apply f.allHolds hi z (book.leaves p d) l (f.advancePos hi l step yes) ending
    exact (f.indicated hi v' body).2.mpr
      ⟨zero,(f.indicated hi v' (argR body)).2.mpr ⟨next,bad⟩⟩
  obtain ⟨w',z',m,fwd,walk,digit⟩ := recallOmega o base book f hi
    (argR (argR body)) xi step ending (a.step path) h
  have le₁ : le n (S (S (S (S (S (S (S n))))))) := by
    have t : le n (add (num 7) n) := le_add_left ..
    rw [numeral 6,numeral 5,numeral 4,numeral 3,numeral 2,numeral 1,numeral 0,
      succ_add,succ_add,succ_add,succ_add,succ_add,succ_add,succ_add,zero_add] at t
    exact t
  obtain ⟨y,u,_⟩ := Frame.cut walk le₁
  exact ⟨w',y,m,fwd,u,digit⟩

theorem naturalInput (base : lt (num 1) h) {a : Nat} (i : Fin a)
    (l : lt (num (LTF.B.ArithGraph.natural i).body.code) d)
    (yes : Positive B v (num (LTF.B.ArithGraph.natural i).body.code) w)
    (step : (Space L (slots p d) K (S (peak d))).Step (add (num 9) n) w z) :
    ∃ w' z' m, Further (spanSize (S K)) w w' ∧
      (Space L (slots p d) K (S (peak d))).Step n w' z' ∧ Digit J w' (num i.val) m := by
  rw [Names.naturalCodeAt] at l yes
  rw [numeral 8,numeral 7,numeral 6,numeral 5,numeral 4,numeral 3,numeral 2,numeral 1,
    numeral 0,succ_add,succ_add,succ_add,succ_add,succ_add,succ_add,succ_add,
    succ_add,succ_add,zero_add] at step
  have ne {x y : Nat} (h : x ≠ y) : (num x : M) ≠ num y := fun e => h (num_inj.mp e)
  obtain ⟨a,b,c⟩ := Names.setSlot_ne i.val
  exact naturalRead o book f hi base l (ne a) (ne b) (ne c)
    (ne (by decide)) (ne (by decide)) (ne (by decide)) yes step

#print axioms naturalRead
#print axioms naturalInput
end LTF.TOP3.Command.Age.Matrix
