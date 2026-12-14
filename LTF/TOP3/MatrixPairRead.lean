import LTF.TOP3.MatrixPairBody
import LTF.TOP3.FullPair
import LTF.TOP3.ExpiryAt

/-! For each action on the original column, collection returns
representatives of exactly the two entries. Read them through
the comparison table at the actual index of the observation. -/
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
open Heredity
open Names (pairBody pairCode)
variable {rank : M → M} {G : Graded P raw rank s}
  {I : Scale C.series (Expiry.restrictedRows G p) (Expiry.look G p) (S K)}
  {w z : StateAt C.series (slots (Expiry.finite G p) d) K (S (peak d))}
  {r₀ q V₀ : M}

theorem Book.readable {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}
    (f : Book J U) : J.Readable := by
  refine ⟨U,f.dp,?_⟩
  intro i a j x y t l r
  exact f.read i t l r

theorem representedPair (book : Book I U)
    (rep : Expiry.Represents G p V₀ (couple (Expiry.slots G p) V₀ x y) u)
    (a : (Expiry.slots G p).ok V₀ x) (b₀ : (Expiry.slots G p).ok V₀ y)
    (row : Row T h q) (size : le (T.action q (S V₀)) (w.1.col (num 0))) (f : Index w k) :
    PairAt I k w.1.col (P.push q x) (P.push q y) (P.push q u) := by
  have lim := lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self V₀)))
    (lt_of_le_of_lt size (w.1.front.bound (zero_le _)))
  have small : ∀ r z, couple (Expiry.slots G p) V₀ x y r z →
      (Expiry.slots G p).ok (T.action r V₀) z := by
    rintro r z ⟨action,top,rfl|rfl⟩
    · exact (Expiry.slots G p).valid a action top
    exact (Expiry.slots G p).valid b₀ action top
  have low := le_trans (indexBound (w := w) f) (le_of_lt (lt_succ_self _))
  intro t ok
  rw [rep.read (J := I) book.readable low (sight (w := w) (I.low low)) row size small ok]
  constructor
  · rintro ⟨z,⟨_,_,eq|eq⟩,h⟩
    · subst z
      exact .inl h
    subst z
    exact .inr h
  rintro (h|h)
  · exact ⟨_,⟨row,lim,.inl rfl⟩,h⟩
  exact ⟨_,⟨row,lim,.inr rfl⟩,h⟩

#print axioms representedPair
end LTF.TOP3.Command.Age.Matrix
