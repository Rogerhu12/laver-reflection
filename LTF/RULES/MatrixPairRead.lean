import LTF.RULES.MatrixTracked
import LTF.RULES.MatrixAliases
import LTF.TOP3.ExpiryAt
import LTF.TOP3.FullPair

/-! Read the actual collected pair at every current matrix index.
Its equality labels use the next level, so the reverse implication
from membership is read after one real stack step. -/
namespace LTF.RULES.MatrixPairRead
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize Trace)
open Heredity (Graded)
open MatrixTracked (Follow Tracked)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K B v j i k r x z y a n q X : M}
  {T : Table s t} {P : Slots T h M}
  {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {C : Chain T h H l X} {U : M → M → Prop}
  {J : Scale C.series (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S K)}
  {base : Point C.series (Env.slots (Heredity.Expiry.finite g p) d)}
  {w u : StateAt C.series (Env.slots (Heredity.Expiry.finite g p) d) K j}

def PairAt (base : Point C.series (Env.slots (Heredity.Expiry.finite g p) d))
    (x z y : M) :=
  Heredity.Expiry.Represents g p (base.col H)
    (Heredity.couple (Heredity.Expiry.slots g p) (base.col H) x z) y

private theorem readable (book : Book J U) : J.Readable :=
  ⟨U,book.dp,fun bound left right => book.read _ bound left right⟩

theorem read (book : Book J U) (rep : PairAt base x z y)
    (left : (Heredity.Expiry.slots g p).ok (base.col (num 0)) x)
    (right : (Heredity.Expiry.slots g p).ok (base.col (num 0)) z)
    (track : Follow base y k r w.1.arg w.1.col q)
    (bound : le n (S K))
    (valid : (Heredity.Expiry.slots g p).ok (w.1.col (num 0)) a) :
    (J.mem n).holds (a,P.push q y) w.1.col ↔
      (J.level n).holds (a,P.push q x) w.1.col ∨
      (J.level n).holds (a,P.push q z) w.1.col := by
  have support := base.front.mono (zero_le _) (le_refl _)
  have family := Heredity.pairFamily (Heredity.Expiry.finite g p)
    (Heredity.Expiry.restrictedLocal g p)
    ((Heredity.Expiry.slots g p).extend left support base.front.top)
    ((Heredity.Expiry.slots g p).extend right support base.front.top)
  have low := lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self (base.col H))))
    (lt_of_le_of_lt track.fits (w.1.front.bound (zero_le _)))
  have read := Heredity.Expiry.Represents.read rep (readable book) bound
    (sight (w := w) (J.low bound)) track.row track.fits
    (fun i z hit => (family.small hit).2.2) valid
  constructor
  · intro member
    obtain ⟨v,⟨_,_,same⟩,near⟩ := read.mp member
    rcases same with rfl|rfl
    · exact .inl near
    exact .inr near
  rintro (left|right)
  · exact read.mpr ⟨_,⟨track.row,low,.inl rfl⟩,left⟩
  exact read.mpr ⟨_,⟨track.row,low,.inr rfl⟩,right⟩

theorem equalAfter (book : Book J U)
    (lines : Lines C.series (Env.edit (Heredity.Expiry.finite g p) d)
      (atomAt C.series raw U d b) K (spanSize (S K)) B v d)
    (low : lt (equal i k) d) (index : Index w n)
    (left : Env.At d b w.1.arg i x) (right : Env.At d b w.1.arg k z)
    (near : (J.level n).holds (x,z) w.1.col)
    (step : (Space C.series (Env.slots (Heredity.Expiry.finite g p) d) K j).Step
      (num 1) w u) : Positive B v (equal i k) u := by
  have valid : Env.Good (Heredity.Expiry.slots g p) d b
      (w.1.col (num 0)) w.1.arg := w.1.valid
  have bound : le n (S K) := le_trans (indexBound index) (le_of_lt (lt_succ_self _))
  obtain ⟨m,last⟩ := Stack.link (zero_le _) u.2.property
  have step' : (Space C.series (Env.slots (Heredity.Expiry.finite g p) d) K j).Step
      (S (num 0)) w u := by rw [← numeral 0]; exact step
  have drop := MatrixAliases.indexFalls index last step'
  have time := Trace.ofStep step.1
  have eq := J.restrict bound (succ_le_of_lt drop) (time.ends (J.low bound))
    (time.keep (valid.ok left)) (time.keep (valid.ok right))
    (time.retain (A := J.level n) (J.low bound) (valid.ok left) (valid.ok right) near)
  exact (book.eqHere (w := u) lines low last
    (by rw [step.1.2.1]; exact left) (by rw [step.1.2.1]; exact right)).mpr eq

#print axioms read
#print axioms equalAfter
end LTF.RULES.MatrixPairRead
