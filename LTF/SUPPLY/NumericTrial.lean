import LTF.F.TrialVisits
import LTF.D.Digits

/-! A trial's first column head is above its requested internal length.
The column-index argument uses definable PA induction, including for
nonstandard indices. -/
namespace LTF.SUPPLY.Numeric
open Laver.Arith LTF.A.Model
open LTF.D.Internal (readF below)
open LTF.D.Internal.Supply (Fields column adjacent slots)
open LTF.F.Live (failed firstColumn)

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

/-- The actual radix-digit graph used by D's checker. -/
def DigitAt (d z i x : M) : Prop :=
  lt x d ∧ ∃ q, lt q (S z) ∧ ∃ t, lt t (pow d i) ∧
    z = add t (mul (pow d i) (add x (mul d q)))

theorem satDigit (ρ : Fin n → M) (d z i x : Term n) :
    sat ρ (readF d z i x) ↔
      DigitAt (val ρ d) (val ρ z) (val ρ i) (val ρ x) := by
  simp only [readF, digitF, BForm.toForm, sat_and, sat_ex, sat,
    val_lift, val, DigitAt, S] <;> rfl

theorem digitUnique {d z i x y : M}
    (hx : DigitAt d z i x) (hy : DigitAt d z i y) : x = y := by
  let p : Form 5 := readF (.var 4) (.var 3) (.var 2) (.var 1)
  let q : Form 5 := readF (.var 4) (.var 3) (.var 2) (.var 0)
  have proof : Proof [] (.imp p (.imp q (.eq (.var 1) (.var 0)))) :=
    .intro (.intro (LTF.D.Internal.functionalRead
      (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)
      ((Proof.here p []).more q) (.here q [p])))
  let ρ := ext y (ext x (ext i (ext z (ext d Fin.elim0))))
  have h := sound proof ρ
  exact h ((satDigit ρ (.var 4) (.var 3) (.var 2) (.var 1)).mpr hx)
    ((satDigit ρ (.var 4) (.var 3) (.var 2) (.var 0)).mpr hy)

/-- A strictly increasing coded column dominates its index. -/
theorem indexBound (H d z k x : M)
    (step : ∀ j, lt j H → ∃ a b,
      DigitAt d z j a ∧ DigitAt d z (S j) b ∧ lt a b)
    (hk : le k H) (hx : DigitAt d z k x) : le k x := by
  let P := fun j : M => le j H → ∀ y, DigitAt d z j y → le j y
  have dp : Definable P := by
    unfold P le DigitAt S
    definable
  have all : P k := by
    apply induction_on k dp
    · intro _ y _
      exact zero_le y
    · intro j ih hj y hy
      have before : lt j H := lt_of_lt_of_le (lt_succ_self j) hj
      obtain ⟨a,b,ha,hb,ab⟩ := step j before
      have ja : le j a := ih (le_of_lt before) a ha
      have jb : le (S j) b := succ_le_of_lt (lt_of_le_of_lt ja ab)
      rw [digitUnique hy hb]
      exact jb
  exact all hk x hx

theorem columnBound (ρ : Fin n → M) (H d z : Term n)
    (h : sat ρ (column H d z)) (k x : M)
    (hk : le k (val ρ H)) (hx : DigitAt (val ρ d) (val ρ z) k x) : le k x := by
  apply indexBound (val ρ H) (val ρ d) (val ρ z) k x _ hk hx
  simp only [column, below, adjacent, sat_ex, sat_and, satDigit,
    sat, val_lift, Laver.Arith.next, val] at h
  exact h

/-- This is the first-column head used by Decode.qualifies, rather than
merely the larger level at the head of the packed trial. -/
theorem checkedCofinal (η : Fin 33 → M) (h : sat η slots.checked) :
    lt (η 32) (η 23) := by
  have raw := h
  simp only [Fields.checked, Fields.common, Fields.facts, sat_and] at raw
  have count : lt (η 32) (η 27) := raw.1.2.1.2.1
  have height : S (η 30) = η 27 := raw.1.2.1.2.2
  have col : sat η (column (.var 27) (.var 26) (.var 28)) := raw.1.2.2.2.2.1
  have prev : sat η (readF (.var 26) (.var 28) (.var 30) (.var 22)) :=
    raw.1.2.2.2.1.1
  have hk : le (η 30) (η 27) := by
    rw [← height]
    exact le_of_lt (lt_succ_self _)
  have index : le (η 30) (η 22) :=
    columnBound η (.var 27) (.var 26) (.var 28) col (η 30) (η 22) hk
      ((satDigit η (.var 26) (.var 28) (.var 30) (.var 22)).mp prev)
  rw [← height] at count
  have fit := ((sat_and ..).mp raw.2).1
  obtain ⟨v,hv⟩ := (sat_ex ..).mp fit
  have both := (sat_and ..).mp hv
  have eq : v = η 22 := ((sat_and ..).mp both.1).1
  have bound : lt v (η 23) := both.2
  rw [eq] at bound
  exact lt_of_le_of_lt (le_trans (lt_succ.mp count) index) bound

theorem firstColumnLarge (ρ : Fin 3 → M) (r i : M)
    (hf : sat (ext r (ext i ρ)) failed) :
    ∃ η : Fin 33 → M, sat η slots.checked ∧
      η 31 = r ∧ η 32 = i ∧ lt i (η 23) := by
  obtain ⟨η,hη,hr,hi,_⟩ := firstColumn ρ r i hf
  refine ⟨η,hη,hr,hi,?_⟩
  rw [← hi]
  exact checkedCofinal η hη

/-- Every entry is below the code of the very list that contains it. -/
theorem entryBound {z j v : M} (h : Gets z j v) : lt v z := by
  obtain ⟨w,_,hw⟩ := h
  exact lt_of_lt_of_le (fst_lt_pair v w) (lt_succ.mp hw.2.1)

#print axioms checkedCofinal
#print axioms firstColumnLarge
end LTF.SUPPLY.Numeric
