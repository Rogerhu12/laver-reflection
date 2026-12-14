import LTF.TOP3.NameFixed

/-! T3-R. A minimal member remains a valid witness to the universal
disjointness test, even when the test argument has no preimage. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}


def disjointTest (i j k : M) := quant k (arrow (holds k j) (opposite (holds k i)))
def foundMin (i j k : M) := existsC j (conj (holds j i) (disjointTest i j k))

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f


theorem disjointYes (hc : lt (disjointTest (num 0) (num 1) (num 2)) d)
    (m : minimumTest L p d w) (e : (frame L p d).Step (num 2) w z) :
    (signs L p v hd (disjointTest (num 0) (num 1) (num 2))).pos z := by
  unfold disjointTest at hc ⊢
  apply f.allYes (k := 1) (D := minimumTest L p d) hc e m
  rintro w u y step ⟨x,z,a,b,t⟩ hit
  obtain ⟨q,c⟩ := get u (varLow hc)
  have h := subLow hc
  by_cases r : mem q z
  · apply (f.imp h).right step
    rw [f.flip (argR h)]
    have ne : (num 0 : M) ≠ num 2 := fun e => (show (0 : Nat) ≠ 2 by decide) (num_inj.mp e)
    exact memNo g hd (insideNeg (argR h)) c (a.alt hit ne) (t.2 q r)
  · have ne : (num 1 : M) ≠ num 2 := fun e => (show (1 : Nat) ≠ 2 by decide) (num_inj.mp e)
    exact (f.imp h).left step (memNo g hd (argL h) c (b.alt hit ne) r)

theorem minimalYes (hc : lt (foundMin (num 0) (num 1) (num 2)) d)
    (a : Load w (num 0) x) (m : ∃ y, mem y x) (e : (frame L p d).Step (num 6) w z) :
    (signs L p v hd (foundMin (num 0) (num 1) (num 2))).pos z := by
  unfold foundMin at hc ⊢
  obtain ⟨y,b,t⟩ := foundation a.ok.2 m
  obtain ⟨u,hit,c⟩ := install (y := y) w (exLow hc).1 ⟨a.ok.1,b⟩
  have ne : (num 0 : M) ≠ num 1 := fun e => (show (0 : Nat) ≠ 1 by decide) (num_inj.mp e)
  have r := a.alt hit ne
  apply f.exLater (k := 4) hc e hit
  intro v' step
  obtain ⟨q,l,h⟩ := Frame.parts (i := 2) (j := 2) step
  have k := (exLow hc).2
  exact f.andYes k h (memYes g hd (conjLow k).1 (c.stable l) (r.stable l) t.1)
    (disjointYes g hd f (conjLow k).2 ⟨x,y,r,c,t⟩ l)

#print axioms minimalYes
end LTF.TOP3.Command.Names
