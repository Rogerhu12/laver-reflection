import LTF.TOP3.NameInfMatrix
import LTF.H6.FreeInfinity

/-! T3-R. The original infinity line has uniform cost seventeen
in the command calculus on the trial's name slots. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}

variable {r : M}

def inductiveSet (i j k r : M) := existsC i (conj (basePoint i j r) (closure i j k r))

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f


theorem infinityCode (p₁ : lt (num 1) h) (hc : lt (inductiveSet i j k r) d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r) :
    LTF.TOP3.Command.Valid (Test.top (frame L p d)) (signs L p v hd) (num 17) (inductiveSet i j k r) := by
  unfold inductiveSet at hc ⊢
  apply validAt
  intro w z step
  obtain ⟨u,hit,a⟩ := install (y := omega M) w (exLow hc).1
    ⟨w.front.bound (zero_le _),omegaDepth (lt_of_lt_of_le p₁ w.front.start)⟩
  apply f.exLater (k := 15) hc step hit
  intro y e
  obtain ⟨q,m,t⟩ := Frame.parts (i := 13) (j := 2) e
  have l := (exLow hc).2
  apply f.andYes l t
  · obtain ⟨o,u₀,u₁⟩ := Frame.parts (i := 5) (j := 8) m
    exact (signs L p v hd _).pos.stable u₁ (baseYes g hd f (conjLow l).1 ij jr a u₀)
  · exact closureYes g hd f p₁ (conjLow l).2 ij ik jk jr kr a m

theorem infinity (p₁ : lt (num 1) h) (hc : lt (num B.ZAx.infinity.form.code) d) :
    LTF.TOP3.Command.Valid (Test.top (frame L p d)) (signs L p v hd) (num 17) (num B.ZAx.infinity.form.code) := by
  have eq : (num B.ZAx.infinity.form.code : M) =
      inductiveSet (num 6) (num 4) (num 5) (num 7) := H6.Free.Infinity.label
  rw [eq] at hc ⊢
  have ne {a b : Nat} (n : a ≠ b) : (num a : M) ≠ num b := fun e => n (num_inj.mp e)
  apply infinityCode g hd f p₁ hc <;> exact ne (by decide)

#print axioms infinity
end LTF.TOP3.Command.Names
