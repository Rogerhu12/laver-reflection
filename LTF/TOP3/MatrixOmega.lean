import LTF.TOP3.MatrixSuccShape
import LTF.TOP3.MatrixZeroTest

/-! The genuine first limit satisfies both hypotheses tested by
the arithmetic compiler. Failure of either universal clause opens
on a shifted assignment with enough time to inspect the labels. -/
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


theorem shiftOmega (o : Original P raw rank) (base : lt (num 1) h)
    (a : Loaded p w i (omega M))
    (m : (Space L (slots p d) K (S (peak d))).Move w z) :
    Loaded p z i (omega M) := by
  obtain ⟨q,r⟩ := Shift.move m
  have b := z.1.front.bound (zero_le _)
  rw [r.2.1] at b
  have old := omegaHere base w.1.front
  have c := a.shift r
  rw [o.step old r.1 b,Names.omegaPush base (lt_of_le_of_lt w.1.front.start old.1) r.1] at c
  exact c

variable (o : Original P raw rank) (pos : lt (num 0) h) (book : Book J U)
  (f : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include o pos book f hi

theorem omegaSeed (base : lt (num 1) h) (l : lt (containsZero i j r) d)
    (ij : i ≠ j) (jr : j ≠ r) (a : Loaded p w i (omega M))
    (step : (Space L (slots p d) K (S (peak d))).Step (S (S (S (S (S n))))) w z) :
    Positive B v (containsZero i j r) z := by
  unfold containsZero at l ⊢
  apply Classical.byContradiction
  intro no
  obtain ⟨x,y,t,m,u,path,h⟩ := f.openAll hi l step no
  obtain ⟨z',b'⟩ := readLabel p y (varLow l)
  have low := subLow l
  obtain ⟨yes,bad⟩ := (f.indicated hi y low).2.mp h
  exact emptyOmega o pos book f hi base (argL low) (argR low) jr b'
    ((shiftOmega o base a m).stay u ij) yes bad (Trace.ofStep path.1)

theorem omegaClosure (base : lt (num 1) h) (l : lt (closedSucc i j k r) d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (a : Loaded p w i (omega M))
    (step : (Space L (slots p d) K (S (peak d))).Step
      (S (S (S (S (S (S (S (S (S c))))))))) w z) :
    Positive B v (closedSucc i j k r) z := by
  unfold closedSucc at l ⊢
  apply Classical.byContradiction
  intro no
  obtain ⟨x,y,t,m,u,path,h⟩ := f.openAll hi l step no
  obtain ⟨x₀,b'⟩ := readLabel p y (varLow l)
  have lim := (shiftOmega o base a m).stay u ij
  have low := subLow l
  obtain ⟨yes,bad⟩ := (f.indicated hi y low).2.mp h
  have low' := argR low
  obtain ⟨k',u',bad'⟩ := (f.allAt hi y low').mp bad
  obtain ⟨t',path',_⟩ := u'.lift path
  obtain ⟨y',label⟩ := readLabel p k' (varLow low')
  obtain ⟨succ,no'⟩ := (f.indicated hi k' (subLow low')).2.mp bad'
  obtain ⟨i',e⟩ := Stack.link (zero_le _) y.2.property
  have hit := (book.memHere (w := y) f (argL low) e b' lim).mp yes
  obtain ⟨n,ok,eq⟩ := (J.atOmega o (omegaHere base y.1.front)).mp hit
  obtain ⟨z,first,tail⟩ := Frame.first path'
  have first' := first
  rw [numeral 0] at first'
  have key : Index k' i' := by unfold Index; rw [← u'.2]; exact e
  have bn : Ok s (k'.1.col (num 0)) (beta n) := by rwa [← u'.1.2.1]
  have rep : Digit J z j n := afterLower o first' key (b'.stay u' jk) bn (by rwa [← u'.1.2.1])
  have fwd : Trace L (S (num 0)) k'.1.col z.1.col := Trace.ofStep first'.1
  have adv := succ_le_of_lt (fwd.forward.before (zero_le _) (zero_le _))
  have sn : Ok s (z.1.col (num 0)) (beta (S n)) :=
    ⟨z.1.front.bound (zero_le _),(Names.betaNext bn.2).1.mono adv adv⟩
  have ls := argL (subLow low')
  have ln := argR (subLow low')
  exact succOmega o pos book f hi base ls ln jr kr rep (label.step first)
    ((lim.stay u' ik).step first) (f.advancePos hi ls first succ)
    (f.advanceNeg hi ln first no') sn (Trace.ofStep tail.1)

#print axioms omegaSeed
#print axioms omegaClosure
end LTF.TOP3.Command.Age.Matrix
