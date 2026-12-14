import LTF.TOP3.MatrixSuccGap
import LTF.TOP3.MatrixStepDigit

/-! The successor test pins down the successor at the first
guard, even if either parameter has a nonliteral representative.
The guard equality is all that is needed to rule out a negative
membership in the old limit ordinal. -/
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


variable (o : Original P raw rank) (pos : lt (num 0) h) (book : Book J U)
  (f : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include o pos book f hi

theorem succShape (l : lt (quant r (succTest i j r)) d)
    (ir : i ≠ r) (jr : j ≠ r) (a : Digit J w i n) (b' : Loaded p w j y)
    (yes : Positive B v (quant r (succTest i j r)) w)
    (m : Ground w i₀ g) (ok : Ok s (w.1.col (num 0)) (beta (S n)))
    (path : Trace L (S (S (S (S (S (S (S c))))))) w.1.col D) :
    (J.level (S g)).holds (y,beta (S n)) D := by
  apply Classical.byContradiction
  intro no
  have bound := le_trans m.bound (le_of_lt (lt_succ_self _))
  obtain ⟨q,G,F,row,e,t,bad⟩ := J.compareEarly bound (Scale.incLe m.bound) (le_refl _)
    path b'.ok (o.first.mpr ok).1 no
  have sm := e.start.bound (zero_le _)
  have grow := T.act_ge (le_of_lt ok.1) q
  have old : Ok s (image T q w.1.col (num 0)) (beta (S n)) :=
    ⟨sm,ok.2.mono grow grow⟩
  rw [o.step ok row sm,Names.betaPush pos (lt_of_le_of_lt w.1.front.start ok.1) row] at bad
  obtain ⟨z,fwd,rfl,age,go⟩ := follow (trimHigh hi) w row e
  have moved := f.forwardPos hi l fwd yes
  have a' := Digit.pass o pos a fwd
  have m' := m.stay age.symm
  rcases bad with left|right
  · exact succExtra o pos book f hi l ir jr a' (go _ _ b') moved m' (okKeep e old) left t
  exact succDeficit o book f hi l ir jr a' (go _ _ b') moved m' (okKeep e old) right t

theorem succOmega (base : lt (num 1) h)
    (l : lt (quant r (succTest i j r)) d) (u : lt (holds j i₁) d)
    (ir : i ≠ r) (jr : j ≠ r) (a : Digit J w i n) (b' : Loaded p w j y)
    (t : Loaded p w i₁ (omega M))
    (yes : Positive B v (quant r (succTest i j r)) w)
    (no : Negative B v (holds j i₁) w)
    (ok : Ok s (w.1.col (num 0)) (beta (S n)))
    (path : Trace L (S (S (S (S (S (S (S c))))))) w.1.col D) : False := by
  obtain ⟨i₀,g,m⟩ := groundAt w
  have eq := succShape o pos book f hi l ir jr a b' yes m ok path
  have bad := book.memGateNo f u m.link m.gate b' t no path
  have high := Scale.incLe m.bound
  have low := le_of_lt (lt_succ_self g)
  have lim := omegaHere base path.stop
  have hit := J.restrict high low (path.ends (J.low high)) (path.keep b'.ok)
    (path.keep (o.first.mpr ok).1) eq
  exact (J.mem g).clash (x := (y,omega M)) (path.stop.cut (J.forbid (le_trans low high)))
    ⟨path.keep b'.ok,(o.first.mpr lim).1⟩ ((J.atOmega o lim).mpr ⟨_,okKeep path ok,hit⟩) bad

#print axioms succShape
#print axioms succOmega
end LTF.TOP3.Command.Age.Matrix
