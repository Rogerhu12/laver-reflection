import LTF.TOP3.DigitPrefix
import LTF.TOP3.MatrixShown

/-! Fix the age prefix of one actual matrix line. A single name
works for every later row and every membership comparison level.
Changing the age prefix uses the two directions of Push separately. -/
namespace LTF.TOP3.Command.Heredity.Expiry.Digits
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Family Seen Scale Look spanSize)
open Names (Fits Ok beta)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m U E H l N X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {Q : M → M → Prop} {D : M → Prop} {C : M → M}

variable {F : M → M} {R : Rows (slots g p) raw} {K : Look (slots g p) raw}
  {L : Series T h H l} {J : Scale L R K N}
open Names (omega)
open Relative (spanStep spanStart)

open Age.Matrix (StateAt Lines Positive plus InRow shownAt)
open Age.Stack (Link Push Live)
variable {c d o B v R₀ K₀ i₀ j₀ w₀ : M} {atom : M → M → M → Prop}
  {w : Point L (Env.slots (finite g p) d)}
  {z₀ : StateAt L (Env.slots (finite g p) d) K₀ j₀}

abbrev request (w : Point L (Env.slots (finite g p) d)) (B v c w₀ o : M)
    (hi : le (add R₀ (Age.Rank.yes c)) H) :=
  numbers (hull L (Env.slots (finite g p) d) hi (plus B v c w₀)) w.col H o w.arg

theorem atClock {chain : Chain T h H l X}
    (w : Point chain.series (Env.slots (finite g p) d))
    (tbl : Lines chain.series (Env.edit (finite g p) d) atom K₀ R₀ B v d)
    (low : lt c d) (hi : le (add R₀ (Age.Rank.yes c)) H)
    (age : Live K₀ (Age.Rank.yes c) w₀) (base : lt (num 1) h)
    (top : lt (S (w.col H)) s) (o : M) :
    ∃ y, Chosen g p (w.col (num 0)) (w.col H) (request w B v c w₀ o hi) y := by
  have dp : Definable (plus B v c w₀) := by
    unfold Definable plus Relative.Assembly.cell
    repeat' first
      | apply dp_mark
      | apply dp_and
      | apply dp_lt
      | apply dt_pair
      | apply dt_const
      | apply dt_var
  have a := ((tbl _ low).1.1.closed age).rep hi
  exact inColumn base w.front top w.valid
    (Relative.fromColumn (c := chain) (Env.liftFinite (finite g p) d) a dp hi w) o

theorem forward
    (tbl : Lines L (Env.edit (finite g p) d) atom K₀ R₀ B v d)
    (low : lt c d) (hi : le (add R₀ (Age.Rank.yes c)) H)
    (age : Live K₀ (Age.Rank.yes c) w₀)
    (t : Link (Age.Rank.yes c) j₀ z₀.2.val i₀)
    (later : Push (Age.Rank.yes c) w₀ i₀)
    (yes : (hull L (Env.slots (finite g p) d) hi (plus B v c w₀)).holds
      z₀.1.arg z₀.1.col) : Positive B v c z₀ := by
  have r := (tbl _ low).1.1
  exact ⟨_,t,r.push hi age (t.live z₀.2.property) later z₀.1
    ((r.hullAt hi age z₀.1).mpr yes)⟩

theorem reverse
    (tbl : Lines L (Env.edit (finite g p) d) atom K₀ R₀ B v d)
    (low : lt c d) (hi : le (add R₀ (Age.Rank.yes c)) H)
    (age : Live K₀ (Age.Rank.yes c) w₀)
    (t : Link (Age.Rank.yes c) j₀ z₀.2.val i₀)
    (earlier : Push (Age.Rank.yes c) i₀ w₀)
    (yes : Positive B v c z₀) :
    (hull L (Env.slots (finite g p) d) hi (plus B v c w₀)).holds
      z₀.1.arg z₀.1.col := by
  have r := (tbl _ low).1.1
  exact (r.hullAt hi age z₀.1).mp
    (r.push hi (t.live z₀.2.property) age earlier z₀.1
      ((shownAt (w := z₀) (U := plus B v c) t).mp yes))

#print axioms atClock
#print axioms reverse
end LTF.TOP3.Command.Heredity.Expiry.Digits
