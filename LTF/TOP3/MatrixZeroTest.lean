import LTF.TOP3.MatrixBaseTest

/-! Universal emptiness forces equality to the first numeral at
every index. The proof tests the actual raw member only after the
original separating move. -/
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

omit o pos in
theorem emptyClash (l : lt (quant r (opposite (holds r i))) d)
    (ne : i ≠ r) (a : Loaded p w i x)
    (yes : Positive B v (quant r (opposite (holds r i))) w)
    (hit : raw (w.1.col (num 0)) y x) : False := by
  obtain ⟨u,t,b⟩ := install p w (varLow l) (E.member a.ok hit)
  apply f.allHolds hi w (book.leaves p d) l yes t
  apply (f.negAt hi u (subLow l)).2.mpr
  apply book.rawAt f (insideNeg (subLow l)) b (a.stay t ne)
  rw [← t.1.2.1]
  exact hit

theorem emptySame (l : lt (quant r (opposite (holds r i))) d)
    (ne : i ≠ r) (a : Loaded p w i x)
    (yes : Positive B v (quant r (opposite (holds r i))) w)
    (step : Trace L (S (S (S (S n)))) w.1.col D)
    (q : le k (S K)) : (J.level k).holds (x,beta (num 0)) D := by
  apply Classical.byContradiction
  intro no
  have old := zeroHere pos w.1.front
  obtain ⟨j,G,row,path,h⟩ := J.compare q (le_refl _) step a.ok (o.first.mpr old).1 no
  have sm := path.start.bound (zero_le _)
  rw [o.step old row sm,Names.betaPush pos (lt_of_le_of_lt w.1.front.start old.1) row] at h
  rcases h with ⟨y,t,_⟩|⟨y,t,_⟩
  · obtain ⟨u,fwd,col,_,act⟩ := follow (trimHigh hi) w row path
    exact emptyClash (y := y) book f hi l ne (act _ _ a) (f.forwardPos hi l fwd yes) (by rwa [col])
  obtain ⟨m,v,_⟩ := (Relative.Look.betaEdge o (zeroHere pos path.stop)).mp t
  exact not_lt_zero m v

theorem emptyOmega (base : lt (num 1) h)
    (l : lt (quant r (opposite (holds r i))) d) (c : lt (holds i j) d)
    (ne : i ≠ r) (a : Loaded p w i x) (t : Loaded p w j (omega M))
    (yes : Positive B v (quant r (opposite (holds r i))) w)
    (no : Negative B v (holds i j) w)
    (step : Trace L (S (S (S (S n)))) w.1.col D) : False := by
  obtain ⟨k,b⟩ := Stack.link (zero_le _) w.2.property
  have q := le_trans (indexBound (w := w) b) (le_of_lt (lt_succ_self _))
  have eq := emptySame o pos book f hi l ne a yes step q
  have deny := book.memNo (w := w) f c b a t no step
  have lim := omegaHere base step.stop
  exact (J.mem k).clash (x := (x,omega M)) (step.stop.cut (J.forbid q))
    ⟨step.keep a.ok,(o.first.mpr lim).1⟩ ((J.atOmega o lim).mpr ⟨_,zeroHere pos step.stop,eq⟩) deny

#print axioms emptySame
#print axioms emptyOmega
end LTF.TOP3.Command.Age.Matrix
