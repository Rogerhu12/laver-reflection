import LTF.GROWTH.Period
import LTF.TOP3.OrbitSeries

/-! The short growth argument chooses a nonzero row for the initial
orbit. In the original proof of reflection this row was fixed at 1.
All remaining table, edge, shift and cell tests keep their old meanings. -/
namespace LTF.GROWTH.Trial
open LTF.A.Model
open LTF.E.Coded.PAQuery (Digit Act ColumnM)
open LTF.D.Internal (readF)
open LTF.D.Internal.Supply (slots radix usable chain)
open LTF.TOP3.Command (segment)

variable {M : Type} [Ops M]

/-- A strictly increasing orbit starting at the first point moved by K. -/
def Orbit (s c H B : M) :=
  ColumnM H s B ∧ ∃ K start, lt (num 0) K ∧ lt K (pow (num 2) s) ∧
    Digit s B (num 0) start ∧ (∀ x, lt x start → Act s c K x x) ∧
    ∀ j, lt j H → ∃ u v, Digit s B j u ∧ Digit s B (S j) v ∧ Act s c K u v

/-- The slots in the original trial place the length minus one at
32, the height at 27 and the table level at 26. The condition on the
two moving cells also reads the head of column zero in slot 23. -/
def Realizes (η : Fin 33 → M) (length : M) :=
  let w := slots.w
  let len := Laver.Arith.next slots.count
  S (η 32) = length ∧ lt (num 5) (η 27) ∧ le length (η 27) ∧
    S (η 30) = η 27 ∧ TOP3.Trial.Table (η 26) (η 25) ∧
    Digit (η 26) (η 28) (η 30) (η 22) ∧ Digit (η 26) (η 28) (η 27) (η 21) ∧
    Digit (pow (η 26) (S (η 27))) (η 29) (num 0) (η 24) ∧
    Orbit (η 26) (η 25) (η 27) (η 28) ∧
    sat η (usable len w.H w.s w.M slots.B slots.X) ∧
    sat η (chain len w.H w.s w.M w.P slots.X) ∧ sat η w.result

/-- Witness e(x) < time by a coded path of x edges on shortened
columns. Every prefix top is below time. The extra digit of B is
discarded by comparing just the coordinates through predH. -/
def FitsAt (s c predH B time x : M) :=
  let base := pow s (S predH)
  ∃ W z, Digit base W (num 0) z ∧
    (∀ j, le j predH → ∃ v, Digit s B j v ∧ Digit s z j v) ∧
    (∀ i, le i x → ∃ u top, Digit base W i u ∧ ColumnM predH s u ∧
      Digit s u predH top ∧ lt top time) ∧
    (∀ i, lt i x → ∃ u v, Digit base W i u ∧ Digit base W (S i) v ∧
      segment predH s c u v)

def Fits (η : Fin 33 → M) (x : M) :=
  FitsAt (η 26) (η 25) (η 30) (η 28) (η 23) x

variable [IsPA M] {η : Fin 33 → M} {x k l : M}

theorem earlier (h : Fits η k) (b : le x k) : Fits η x := by
  obtain ⟨W,z,d,e,cols,steps⟩ := h
  exact ⟨W,z,d,e,fun i hi => cols i (le_trans hi b),
    fun i hi => steps i (lt_of_lt_of_le hi b)⟩

/-- A single trial suffices for the full input interval. -/
theorem sameTrial (h : Realizes η l) (f : Fits η k) :
    Realizes η l ∧ ∀ x, le x k → Fits η x := ⟨h,fun _ b => earlier f b⟩

#print axioms sameTrial
end LTF.GROWTH.Trial
