import LTF.TOP3.DigitQuery

/-! Build the numerical ordered pair without changing the current
column. A doubleton which normalizes to an ordinal has at most two
predecessors. Only the nesting depth of a bag needs to grow. -/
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

open Relative (Relation slice)
open Relative.Assembly (box packed packedPair pushPair Member Reads)
open LTF.H6.Names (mem)
variable {f : M → M} {r a : M} {A : Relation (slots g p) r}
  {chain : Chain T h H l X}

open Names (Depth Pairing)
open LTF.H6.Names (ord ord_inj comparable mem_bag)

private theorem threeLabels {a b c : M}
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (p : a = x ∨ a = y) (q : b = x ∨ b = y) (r : c = x ∨ c = y) : False := by
  rcases p with h|h <;> rcases q with j|j
  · exact ab (h.trans j.symm)
  · exact r.elim (fun t => ac (h.trans t.symm)) (fun t => bc (j.trans t.symm))
  · exact r.elim (fun t => bc (j.trans t.symm)) (fun t => ac (h.trans t.symm))
  exact ab (h.trans j.symm)

private theorem doubleSmall (v : Pairing x y (beta k)) : le k (num 2) := by
  apply le_of_not_lt
  intro h
  have t : lt (num 1 : M) (num 2) := num_lt.mpr (by decide)
  have z : lt (num 0 : M) (num 2) := lt_trans zero_lt_one t
  have labels {i : M} (q : lt i k) : beta i = x ∨ beta i = y :=
    (v _).mp (comparable.mpr (.inr ⟨rfl,q⟩))
  have ne {i j : M} (q : lt i j) : beta i ≠ beta j := by
    intro e
    rw [(ord_inj e).2] at q
    exact lt_irrefl _ q
  exact threeLabels (ne zero_lt_one) (ne t) (ne z)
    (labels (lt_trans z h)) (labels (lt_trans t h)) (labels h)

theorem fitDouble (wide : lt (num 2) u) (low : le n u)
    (a : Depth u n x) (c : Depth u n y) :
    ∃ z, Depth u (S n) z ∧ Pairing x y z := by
  have a' := a.mono (le_refl _) low
  have c' := c.mono (le_refl _) low
  obtain ⟨z,d,r⟩ := Names.pairing a' c'
  refine ⟨z,?_,r⟩
  rcases d.view with ⟨j,k,rfl,_⟩|⟨_,b,rfl,_,normal,_⟩
  · obtain rfl := (r.bounded a' c').finite
    exact Names.ordDepth _ (lt_of_le_of_lt (zero_le _) wide)
      (lt_of_le_of_lt (doubleSmall r) wide)
  refine Names.bagDepth (lt_succ_self n) normal ?_
  intro t hit
  rcases (r t).mp (mem_bag.mpr hit) with rfl|rfl
  · exact a
  exact c

theorem fitPair (wide : lt (num 2) u) (top : lt u s)
    (a : Fits u i) (c : Fits u (f i)) : ∃ z, Ok s u z ∧ pairAt f i z := by
  have low := lt_of_le_of_lt (zero_le _) wide
  have x : Depth u (num 0) (beta i) := Names.ordFits _ low a
  have y : Depth u (num 0) (beta (f i)) := Names.ordFits _ low c
  obtain ⟨r,d,e⟩ := fitDouble wide (zero_le _) x x
  obtain ⟨t,g,h⟩ := fitDouble wide (zero_le _) x y
  have one : le (S (num 0)) u := succ_le_of_lt low
  obtain ⟨z,q,w⟩ := fitDouble wide one d g
  have l : le (S (S (num 0))) u := by rw [← numeral 0,← numeral 1]; exact le_of_lt wide
  exact ⟨z,⟨top,q.mono (le_refl _) l⟩,r,t,e,h,w⟩

#print axioms fitDouble
#print axioms fitPair
end LTF.TOP3.Command.Heredity.Expiry.Digits
