import LTF.TOP3.MatrixStepDigit

/-! A nonnegative answer to the membership test at an auxiliary
assignment yields a digit on the original assignment. Both clocks
are replayed at the gate which witnessed the failed rejection. -/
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


theorem recallOmega (o : Original P raw rank) (base : lt (num 1) h)
    (book : Book J U)
    (f : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
    (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (l : lt (holds i j) d) (ij : i ≠ j)
    (step : (Space L (slots p d) K (S (peak d))).Step (S (S n)) w z)
    (u : Update (edit p d) j z z') (t : Loaded p z' j (omega M))
    (miss : ¬ Negative B v (holds i j) z') :
    ∃ w' z' m, Further (spanSize (S K)) w w' ∧
      (Space L (slots p d) K (S (peak d))).Step n w' z' ∧ Digit J w' i m := by
  have low : lt i d := lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) l
  obtain ⟨x,a⟩ := readLabel p z low
  have l₁ := Wire.succMono (zero_le (peak d))
  obtain ⟨q,d'⟩ := Stack.link l₁ z.2.property
  have link : Link (S (num 0)) (S (peak d)) z'.2.val q := by rw [← u.2]; exact d'
  apply Classical.byContradiction
  intro failed
  apply miss
  apply book.denyMem f l link (a.stay u ij) t
  intro k gate
  rw [← u.1.2.1]
  intro r row bound yes
  have k₀ := le_trans (Stack.liveZero.mp gate.live) (le_of_lt (lt_succ_self _))
  have small := lt_of_le_of_lt (spanLe k₀) J.high
  have path : Point.Step (S (S n)) w.1 z.1 := step.1
  obtain ⟨_,first,last⟩ := Point.splitEnd path
  obtain ⟨y,v',mov,pay,agree,arg⟩ := Point.compress path first last small row bound
  obtain ⟨a₀,a₁,s₀,s₁,mov',pay',ℓ⟩ := gateRecover l₁ w.2.property z.2.property
    (n := S n) step.2 d' gate
  let y' : StateAt L (slots p d) K (S (peak d)) := (y,⟨a₀,s₀⟩)
  let t' : StateAt L (slots p d) K (S (peak d)) := (v',⟨a₁,s₁⟩)
  have move : (Space L (slots p d) K (S (peak d))).Move w y' := ⟨mov,mov'⟩
  have rep : (Space L (slots p d) K (S (peak d))).Step (S n) y' t' := ⟨pay,pay'⟩
  have front := ((z.1.front.cut (succ_le_of_lt small)).map bound).cut
    (le_of_lt (lt_succ_self _))
  have sm := front.bound (zero_le _)
  have ax : Loaded p y' i (P.push r x) := by
    change At d b y.arg i (P.push r x)
    rw [arg]
    exact Env.moved p z.1.valid row sm a
  have lim := omegaHere base z.1.front
  have hit := (J.mem k).congr (x := (P.push r x,P.push r (omega M)))
    front (y.front.cut (le_of_lt small))
    ⟨P.valid a.ok row sm,P.valid (o.first.mpr lim).1 row sm⟩
    (fun j h => (agree j h).symm) yes
  rw [o.step lim row sm,Names.omegaPush base (lt_of_le_of_lt z.1.front.start lim.1) row] at hit
  obtain ⟨m,bn,eq⟩ := (J.atOmega o (omegaHere base y.front)).mp hit
  obtain ⟨u₁,one,tail⟩ := Frame.first rep
  have one' := one
  rw [numeral 0] at one'
  exact failed ⟨u₁,t',m,(Further.move (trimHigh hi) move).trans
    (Further.step (trimHigh hi) one),tail,afterLower o one' ℓ ax bn eq⟩

#print axioms recallOmega
end LTF.TOP3.Command.Age.Matrix
