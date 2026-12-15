import LTF.TOP3.NameSuccessor

/-! T3-R. The image-time witness to successor closure is installed
only after advancing one step. This pays for the case of a numeral
at the very end of the current range. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}

variable {r : M}

def basePoint (i j r : M) :=
  existsC j (conj (quant r (opposite (holds r j))) (holds j i))

def nextPoint (i j k r : M) :=
  existsC k (conj (quant r (succTest j k r)) (holds k i))

def closure (i j k r : M) :=
  quant j (arrow (holds j i) (nextPoint i j k r))

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f


theorem baseYes (hc : lt (basePoint i j r) d) (ij : i ≠ j) (jr : j ≠ r)
    (a : Load w i (omega M))
    (e : (frame L p d).Step (num 5) w z) :
    (signs L p v hd (basePoint i j r)).pos z := by
  unfold basePoint at hc ⊢
  have low := lt_of_lt_of_le p w.front.start
  obtain ⟨u,hit,b⟩ := install (y := beta (num 0)) w (exLow hc).1
    ⟨w.front.bound (zero_le _),betaDepth low⟩
  apply f.exLater (k := 3) hc e hit
  intro y step
  obtain ⟨q,m,t⟩ := Frame.parts (i := 1) (j := 2) step
  have l := (exLow hc).2
  apply f.andYes l t
  · exact emptyYes g hd f (conjLow l).1 jr b m
  · exact memYes g hd (conjLow l).2 (b.stable m) ((a.alt hit ij).stable m)
      (memOmega.mpr ⟨_,rfl⟩)

theorem nextYes (hc : lt (nextPoint i j k r) d)
    (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (a : Load w i (omega M)) (b : Load w j (beta n))
    (e : (frame L p d).Step (num 11) w z) :
    (signs L p v hd (nextPoint i j k r)).pos z := by
  unfold nextPoint at hc ⊢
  obtain ⟨w',e₁,e₂⟩ := Frame.parts (i := 1) (j := 10) e
  have h₀ := (betaNext b.ok.2).1
  have m := later e₁
  obtain ⟨u,hit,c⟩ := install (y := beta (S n)) w' (exLow hc).1
    ⟨w'.front.bound (zero_le _),h₀.mono m m⟩
  apply f.exLater (k := 8) hc e₂ hit
  intro y step
  obtain ⟨q,m,t⟩ := Frame.parts (i := 6) (j := 2) step
  have l := (exLow hc).2
  apply f.andYes l t
  · exact succYes g hd f (conjLow l).1 jr kr ((b.stable e₁).alt hit jk) c m
  · exact memYes g hd (conjLow l).2 (c.stable m) (((a.stable e₁).alt hit ik).stable m)
      (memOmega.mpr ⟨_,rfl⟩)

theorem closureYes (p₁ : lt (num 1) h) (hc : lt (closure i j k r) d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (a : Load w i (omega M)) (e : (frame L p d).Step (num 13) w z) :
    (signs L p v hd (closure i j k r)).pos z := by
  unfold closure at hc ⊢
  apply f.allYes (k := 12) (D := limitTest L p d i p₁) hc e a
  intro w u z step own hit
  obtain ⟨q,m,t⟩ := Frame.parts (i := 11) (j := 1) step
  have a' : Load w i (omega M) := own
  have b := a'.alt hit ij
  obtain ⟨x,c⟩ := get u (varLow hc)
  have l := subLow hc
  by_cases h : mem x (omega M)
  · obtain ⟨n,rfl⟩ := memOmega.mp h
    exact (f.imp l).right t (nextYes g hd f (argR l) ik jk jr kr b c m)
  · exact (f.imp l).left t (memNo g hd (argL l) (c.stable m) (b.stable m) h)

#print axioms baseYes
#print axioms nextYes
#print axioms closureYes
end LTF.TOP3.Command.Names
