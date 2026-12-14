import LTF.TOP3.MatrixDistinguish

/-! The installed distinguishing member is in the same domain
as every quantified label. Its positive membership uses the current
index, while its negative membership is checked at every first gate. -/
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

def probe (x y i : M) :=
  quant i (iffC (LTF.H.pack 1 [i,x]) (LTF.H.pack 1 [i,y]))

variable (book : Book J U)
  (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
include book g

theorem memberTest (l : lt (LTF.H.pack 1 [i,x]) d) (l' : lt (LTF.H.pack 1 [i,y]) d)
    (hi : lt i d) (ne : x ≠ i) (ne' : y ≠ i) (a : Loaded p w x u) (m : Loaded p w y r)
    (f : Link (S (num 0)) j w.2.val q) (lim : ∀ n, Gate K (num 0) q n → le k n)
    (test : ApartAt J k w.1.col u r) :
    ∃ z, Update (edit p d) i w z ∧
      Positive B v (LTF.H.pack 1 [i,x]) z ∧ Negative B v (LTF.H.pack 1 [i,y]) z := by
  obtain ⟨c,t,bound,raw₀,no⟩ := test
  obtain ⟨z,h,z₀⟩ := install p w hi (E.member a.ok raw₀)
  have left := a.stay h ne
  have right := m.stay h ne'
  have link : Link (S (num 0)) j z.2.val q := by rw [← h.2]; exact f
  have hit : raw (z.1.col (num 0)) t u := by rw [← h.1.2.1]; exact raw₀
  obtain ⟨n,ln⟩ := Stack.link (zero_le _) z.2.property
  have small := le_trans (indexBound (w := z) ln) (le_of_lt (lt_succ_self _))
  refine ⟨z,h,(book.memHere (w := z) g l ln z₀ left).mpr
    (J.hit small (sight (w := z) (J.low small)) left.ok hit),?_⟩
  apply book.denyMem g l' link z₀ right
  intro t gate
  have low := le_trans (Stack.liveZero.mp gate.live) (le_of_lt (lt_succ_self _))
  apply noAtHigher J low (le_trans bound (lim t gate)) (sight (w := z) (le_refl _)) z₀.ok right.ok
  rw [← h.1.2.1]
  exact no

theorem probeFails (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
    {w : StateAt L (slots p d) K (S (peak d))}
    (l : lt (probe x y i) d) (ne : x ≠ i) (ne' : y ≠ i)
    (a : Loaded p w x u) (m : Loaded p w y r)
    (f : Link (S (num 0)) (S (peak d)) w.2.val q)
    (lim : ∀ n, Gate K (num 0) q n → le k n)
    (test : ApartAt J k w.1.col u r ∨ ApartAt J k w.1.col r u) :
    Negative B v (probe x y i) w := by
  have c := subLow l
  have t := iffLow c
  apply (g.allAt hi w l).mpr
  rcases test with h|h
  · obtain ⟨z,u,p₀,n₀⟩ := memberTest book g t.1 t.2 (varLow l) ne ne' a m f lim h
    exact ⟨z,u,(g.iffParts hi z c).2.mpr (.inl ⟨p₀,n₀⟩)⟩
  obtain ⟨z,u,p₀,n₀⟩ := memberTest book g t.2 t.1 (varLow l) ne' ne m a f lim h
  exact ⟨z,u,(g.iffParts hi z c).2.mpr (.inr ⟨p₀,n₀⟩)⟩

#print axioms memberTest
#print axioms probeFails
end LTF.TOP3.Command.Age.Matrix