import LTF.TOP3.NameNumeral

/-! The first limit ordinal satisfies both premises of the actual
definition of naturalness used in the arithmetic translation. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}
variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem omegaZero (p₁ : lt (num 1) h)
    (hc : lt (containsZero i j r) d) (ij : i ≠ j) (jr : j ≠ r)
    (a : Load w i (omega M)) (e : (frame L p d).Step (num 4) w z) :
    (signs L p v hd (containsZero i j r)).pos z := by
  unfold containsZero at hc ⊢
  apply f.allYes (k := 3) (D := limitTest L p d i p₁) hc e a
  intro w u z step own hit
  have a' : Load w i (omega M) := own
  obtain ⟨x,b⟩ := get u (varLow hc)
  obtain ⟨_,m,t⟩ := Frame.parts (i := 2) (j := 1) step
  have l := subLow hc
  by_cases h : x = beta (num 0)
  · exact (f.imp l).right t (memYes g hd (argR l) (b.stable m)
      ((a'.alt hit ij).stable m) (memOmega.mpr ⟨_,h⟩))
  exact (f.imp l).left t (nonemptyNo g hd f (argL l) jr b h m)

theorem omegaNext (p₁ : lt (num 1) h)
    (hc : lt (quant k (arrow (quant r (succTest j k r)) (holds k i))) d)
    (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (a : Load w i (omega M)) (b : Load w j (beta n))
    (e : (frame L p d).Step (num 10) w z) :
    (signs L p v hd (quant k (arrow (quant r (succTest j k r)) (holds k i)))).pos z := by
  let D := (limitTest L p d i p₁).both (naturalTest L p d j n)
  apply f.allYes (k := 9) (D := D) hc e ⟨a,b⟩
  intro w u z step own hit
  have a' : Load w i (omega M) := own.1
  have b' : Load w j (beta n) := own.2
  obtain ⟨x,c⟩ := get u (varLow hc)
  obtain ⟨_,m,t⟩ := Frame.parts (i := 8) (j := 1) step
  have l := subLow hc
  by_cases h : x = beta (S n)
  · exact (f.imp l).right t (memYes g hd (argR l) (c.stable m)
      ((a'.alt hit ik).stable m) (memOmega.mpr ⟨_,h⟩))
  exact (f.imp l).left t (differentSucc g hd f (argL l) jr kr (b'.alt hit jk) c h m)

theorem omegaStep (p₁ : lt (num 1) h)
    (hc : lt (closedSucc i j k r) d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (a : Load w i (omega M)) (e : (frame L p d).Step (num 12) w z) :
    (signs L p v hd (closedSucc i j k r)).pos z := by
  unfold closedSucc at hc ⊢
  apply f.allYes (k := 11) (D := limitTest L p d i p₁) hc e a
  intro w u z step own hit
  have a' : Load w i (omega M) := own
  have b := a'.alt hit ij
  obtain ⟨x,c⟩ := get u (varLow hc)
  obtain ⟨_,m,t⟩ := Frame.parts (i := 10) (j := 1) step
  have l := subLow hc
  by_cases h : mem x (omega M)
  · obtain ⟨n,rfl⟩ := memOmega.mp h
    exact (f.imp l).right t (omegaNext g hd f p₁ (argR l) ik jk jr kr b c m)
  exact (f.imp l).left t (memNo g hd (argL l) (c.stable m) (b.stable m) h)

#print axioms omegaZero
#print axioms omegaStep
end LTF.TOP3.Command.Names
