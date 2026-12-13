import LTF.UG3.Changing

/-! Relativize a formula with freely chosen values for its free names.
    Bound names are put in a separate consecutive block. The block
    cannot capture any of the old values. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Three (off tag fresh alpha)
set_option maxRecDepth 8192

open Coordinates (replace)

def depth : Formula → Nat
  | eq _ _ | mem _ _ => 0
  | neg p => depth p
  | imp p q => max (depth p) (depth q)
  | all _ p => depth p + 1

def realize (v z : Nat) (vals : Nat → Nat) : Formula → Formula
  | eq i j => eq (vals i) (vals j)
  | mem i j => mem (vals i) (vals j)
  | neg p => neg (realize v z vals p)
  | imp p q => imp (realize v z vals p) (realize v z vals q)
  | all i p => all z (imp (mem z v) (realize v (z+1) (replace vals i z) p))

variable {Γ : List Formula} {v i x y z : Nat} {p q : Formula} {vals : Nat → Nat}

theorem absent (p : Formula) (z : Nat) (v0 : x ≠ v) (a : ∀ j, x ≠ vals j) :
    (realize v z vals p).occurs x = false := by
  induction p generalizing z vals with
  | eq i j | mem i j => simp [realize,occurs,a i,a j]
  | neg p hp => exact hp z a
  | imp p q hp hq => simp [realize,occurs,hp z a,hq z a]
  | all i p hp =>
    by_cases n : x = z
    · simp [realize,occurs,n]
    · have b : ∀ j, x ≠ replace vals i z j := by
        intro j
        by_cases d : i = j
        · simpa [replace,d] using n
        · simpa [replace,d] using a j
      simp [realize,occurs,n,v0,hp (z+1) b]

theorem renameValues (p : Formula) (z : Nat) (v0 : v ≠ x)
    (fr : ∀ j, z ≤ j → j < z + depth p → j ≠ x ∧ j ≠ y)
    (dst : Nat → Nat) (h : ∀ j, substAt x y (vals j) = dst j) :
    (realize v z vals p).allowed x y = true ∧
    (realize v z vals p).change x y = realize v z dst p := by
  induction p generalizing z vals dst with
  | eq i j | mem i j =>
    have b := h i
    have d := h j
    unfold substAt at b d
    simp [realize,allowed,change,b,d]
  | neg p hp =>
    obtain ⟨a,b⟩ := hp (vals := vals) z fr dst h
    simp [realize,allowed,change,a,b]
  | imp p q hp hq =>
    simp only [depth] at fr
    obtain ⟨a,b⟩ := hp (vals := vals) z (fun j e f => fr j e (by omega)) dst h
    obtain ⟨c,d⟩ := hq (vals := vals) z (fun j e f => fr j e (by omega)) dst h
    simp [realize,allowed,change,a,b,c,d]
  | all i p hp =>
    simp only [depth] at fr
    obtain ⟨u,w⟩ := fr z (Nat.le_refl _) (by omega)
    have k : ∀ j, substAt x y (replace vals i z j) = replace dst i z j := by
      intro j
      by_cases n : i = j
      · simp [replace,substAt,n,u]
      · simpa [replace,n] using h j
    obtain ⟨a,b⟩ := hp (vals := replace vals i z) (z+1)
      (fun j e f => fr j (by omega) (by omega)) (replace dst i z) k
    simp [realize,allowed,change,u,w,v0,a,b]

def byName (v z : Nat) (vals : Nat → Nat) (i : Nat) (p : Formula) (x : Nat) :=
  imp (mem x v) (realize v (z+1) (replace vals i x) p)

def renameOne (d : Seq Γ (all x (byName v z vals i p x)))
    (v0 : v ≠ x) (v1 : v ≠ y) (n : y ≠ x)
    (a : ∀ j, vals j ≠ x) (b : ∀ j, vals j ≠ y)
    (u : ∀ j, z+1 ≤ j → j < z+1 + depth p → j ≠ x ∧ j ≠ y) :
    Seq Γ (all y (byName v z vals i p y)) := by
  have f : ∀ j, y ≠ replace vals i x j := by
    intro j
    by_cases e : i = j
    · simpa [replace,e] using n
    · simpa [replace,e] using (b j).symm
  have h := absent p (z+1) v1.symm f
  have k : ∀ j, substAt x y (replace vals i x j) = replace vals i y j := by
    intro j
    by_cases e : i = j <;> simp [replace,substAt,e,a j]
  obtain ⟨l,r⟩ := renameValues (vals := replace vals i x) p (z+1) v0 u (replace vals i y) k
  apply changeAll d
  · simp [byName,occurs,h,n,v1.symm]
  · simp [byName,allowed,l]
  · simp [byName,change,r,v0]

def back (d : Seq Γ (iff q (all y (byName v z vals i p y))))
    (v0 : v < z) (ys : z + depth p < y)
    (a : ∀ j, vals j ≠ z) (b : ∀ j, vals j < y) :
    Seq Γ (iff q (realize v z vals (all i p))) := by
  have m : ∀ j, vals j ≠ y := fun j => (Nat.ne_of_lt (b j))
  have h : Seq (q::Γ) (all z (byName v z vals i p z)) :=
    renameOne (d.first.weak.mp Seq.top) (by omega) (Nat.ne_of_lt v0) (by omega)
      m a (fun j e f => by omega)
  have u : Seq (realize v z vals (all i p)::Γ) (all y (byName v z vals i p y)) :=
    renameOne (x := z) Seq.top (Nat.ne_of_lt v0) (by omega) (by omega)
      a m (fun j e f => by omega)
  exact Seq.pair h.intro (d.second.weak.mp u).intro

end LTF.UG3.Arity
