import LTF.RULES.Tag6Accepted
import LTF.TOP3.Padded
import LTF.TOP3.SyntaxReserve

/-! The ordinary translation source alone does not supply the peak-nine
clock assumption.  Its closed K instance has a checked singleton tape
below tower 15.  No failing Time trial is asserted for this true input. -/
namespace LTF.RULES.MatrixSourcePeak
open Laver.Arith LTF.A.Model LTF.B.HeadCheck
open LTF.I.References (Checked)
open LTF.TOP3
open LTF.TOP3.Command.Syntax
variable {M : Type} [Ops M] [IsPA M] {a b n : M}

private def codeOne (k : Nat) (a : M) := pair (num k) (pair a (num 0))
private def codeTwo (k : Nat) (a b : M) := pair (num k) (pair a (pair b (num 0)))

private theorem pairZero (a : M) : pair a (num 0) = pow (num 2) a := by
  rw [pair,mul_zero,← numeral 0,mul_one]

private theorem succDouble {x : M} (positive : lt (num 0) x) :
    le (S (mul (num 2) x)) (mul (num 4) x) := by
  have p := mul_pos zero_lt_two positive
  have h := succ_le_of_lt (lt_add_of_pos_right (mul (num 2) x) p)
  rwa [show (num 4 : M) = add (num 2) (num 2) from num_add 2 2,add_mul]

private theorem onePow (k : Nat) (a : M) :
    le (codeOne k a) (pow (num 2) (add (num k) (add (num 2) a))) := by
  have h := mul_le_mul_left (succDouble (two_pow_pos a)) (pow (num 2) (num k))
  rw [codeOne,pair,pairZero]
  simpa only [pow_add,← num_pow 2 2] using h

private theorem twoPow (k : Nat) (a b : M) :
    le (codeTwo k a b)
      (pow (num 2) (add (num k) (add (num 2) (add a (add (num 2) b))))) := by
  have inner : le (pair a (pair b (num 0)))
      (pow (num 2) (add a (add (num 2) b))) := by
    rw [pair,pairZero]
    simpa only [pow_add,← num_pow 2 2] using
      mul_le_mul_left (succDouble (two_pow_pos b)) (pow (num 2) a)
  have top := le_trans (Wire.succMono (mul_le_mul_left inner (num 2)))
    (succDouble (two_pow_pos (add a (add (num 2) b))))
  have h := mul_le_mul_left top (pow (num 2) (num k))
  change le (codeTwo k a b)
    (mul (pow (num 2) (num k))
      (mul (num 4) (pow (num 2) (add a (add (num 2) b))))) at h
  simpa only [pow_add,← num_pow 2 2] using h

private theorem leftSwap (a b c : M) : add a (add b c) = add b (add a c) := by
  rw [← add_assoc,add_comm a b,add_assoc]

private theorem towerEight (room : le (num 4) n) : le (num 8) (tower n) := by
  have h := towerMono room
  rw [towerFour] at h
  exact le_trans (le_of_lt (num_lt.mpr (by decide : 8 < 16))) h

private theorem oneBound (room : le (num 4) n) {k : Nat} (tag : k < 5)
    (small : lt a (tower n)) :
    lt (codeOne k a) (tower (S (S n))) := by
  have constant : le (add (num k) (num 2) : M) (tower n) := by
    rw [← num_add]
    exact le_trans (le_of_lt (num_lt.mpr (by omega : k + 2 < 8))) (towerEight room)
  have exponent : lt (add (num k) (add (num 2) a)) (pow (num 2) (tower n)) := by
    rw [← add_assoc,add_comm (add (num k) (num 2)) a]
    have h := lt_of_lt_of_le (add_lt_add_right small (add (num k) (num 2)))
      (add_le_add_left constant (tower n))
    exact lt_of_lt_of_le h (le_trans (le_add_right _ _)
      (tripleBound (le_trans (le_of_lt (num_lt.mpr (by decide : 4 < 8)))
        (towerEight room))))
  simpa only [rise] using lt_of_le_of_lt (onePow k a) (pow_lt_pow_two exponent)

private theorem twoBound (room : le (num 4) n) {k : Nat} (tag : k < 5)
    (left : lt a (tower n)) (right : lt b (tower n)) :
    lt (codeTwo k a b) (tower (S (S n))) := by
  have constant : le (add (num k) (num 4) : M) (tower n) := by
    rw [← num_add]
    have h : lt (num (k + 4) : M) (num 9) := num_lt.mpr (by omega)
    rw [numeral 8] at h
    exact le_trans (lt_succ.mp h) (towerEight room)
  have rearrange :
      add (num k) (add (num 2) (add a (add (num 2) b))) =
        add (add a b) (add (num k) (num 4)) := by
    rw [leftSwap (num 2) a,← add_assoc (num 2) (num 2) b,← num_add 2 2,
      leftSwap (num k) a,← add_assoc (num k) (num 4) b,
      add_comm (add (num k) (num 4)) b,← add_assoc]
  have exponent : lt (add (num k) (add (num 2) (add a (add (num 2) b))))
      (pow (num 2) (tower n)) := by
    rw [rearrange]
    have sum := lt_trans (add_lt_add_left right a) (add_lt_add_right left (tower n))
    have h := lt_of_lt_of_le (add_lt_add_right sum (add (num k) (num 4)))
      (add_le_add_left constant (add (tower n) (tower n)))
    exact lt_of_lt_of_le h
      (tripleBound (le_trans (le_of_lt (num_lt.mpr (by decide : 4 < 8)))
        (towerEight room)))
  simpa only [rise] using lt_of_le_of_lt (twoPow k a b) (pow_lt_pow_two exponent)

private theorem numRoom {j : Nat} (h : 4 ≤ j) : le (num 4 : M) (num j) := by
  rcases Nat.lt_or_eq_of_le h with h|rfl
  · exact le_of_lt (num_lt.mpr h)
  exact le_refl _

private theorem oneNum (j : Nat) (room : 4 ≤ j) {k : Nat} (tag : k < 5)
    (small : lt a (tower (num j))) :
    lt (codeOne k a) (tower (num (j + 2))) := by
  simpa only [← numeral] using oneBound (numRoom room) tag small

private theorem twoNum (j : Nat) (room : 4 ≤ j) {k : Nat} (tag : k < 5)
    (left : lt a (tower (num j))) (right : lt b (tower (num j))) :
    lt (codeTwo k a b) (tower (num (j + 2))) := by
  simpa only [← numeral] using twoBound (numRoom room) tag left right

private theorem negCode (a : B.Fm) :
    (num (B.Fm.neg a).code : M) = codeOne 2 (num a.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons]
  rfl

private theorem impCode (a b : B.Fm) :
    (num (B.Fm.imp a b).code : M) = codeTwo 3 (num a.code) (num b.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons]
  rfl

private theorem allCode (i : Nat) (a : B.Fm) :
    (num (B.Fm.all i a).code : M) = codeTwo 4 (num i) (num a.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons]
  rfl

private theorem bottomBound :
    lt (num Tag6Padded.bottom.code : M) (tower (num 6)) := by
  have atom : (num (B.Fm.all 0 (.eq 0 0)).code : M) = num 8240 := rfl
  have five : tower (num 5 : M) = num 65536 :=
    towerNextNum (a := 4) (b := 16) towerFour
  have exponent : lt (add (num 2) (add (num 2) (num 8240)) : M) (num 65536) := by
    rw [← num_add,← num_add]
    exact num_lt.mpr (by decide : 8244 < 65536)
  have bound := lt_of_le_of_lt (onePow 2 (num 8240 : M))
    (pow_lt_pow_two exponent)
  change lt (num (B.Fm.neg (.all 0 (.eq 0 0))).code : M) (tower (num 6))
  rw [negCode,atom,numeral 5,rise,five]
  exact bound

private theorem outputBound :
    lt (num Tag6Padded.tautology.code : M) (tower (num 10)) := by
  have inner := twoNum 6 (by decide) (by decide : 3 < 5)
    (bottomBound (M := M)) (bottomBound (M := M))
  have left := lt_of_lt_of_le (bottomBound (M := M))
    (towerMono (le_of_lt (num_lt.mpr (by decide : 6 < 8))))
  change lt (num (B.Fm.imp Tag6Padded.bottom
    (.imp Tag6Padded.bottom Tag6Padded.bottom)).code : M) _
  rw [impCode,impCode]
  exact twoNum 8 (by decide) (by decide : 3 < 5) left inner

def tape : B.Tape :=
  B.single (.k Tag6Padded.bottom Tag6Padded.bottom) Tag6Padded.tautology

private theorem singleCode (a b c : B.Fm) :
    (num (B.tapeCode (B.single (.k a b) c)) : M) =
      pair (codeTwo 0 (num c.code) (codeOne 0 (codeTwo 0 (num a.code) (num b.code))))
        (num 0) := by
  simp only [B.single,B.tapeCode,B.Line.code,B.Rule.code,B.Origin.code,
    B.node,B.encList,id_eq,numCons]
  rfl

theorem tapeThirteen : lt (num (B.tapeCode tape) : M) (tower (num 13)) := by
  have origin := twoNum 6 (by decide) (by decide : 0 < 5)
    (bottomBound (M := M)) (bottomBound (M := M))
  have rule := oneNum 8 (by decide) (by decide : 0 < 5) origin
  have line := twoNum 10 (by decide) (by decide : 0 < 5)
    (outputBound (M := M)) rule
  rw [tape,singleCode,pairZero,numeral 12,rise]
  exact pow_lt_pow_two line

theorem tapeBound : lt (num (B.tapeCode tape) : M) (tower (num 15)) :=
  lt_of_lt_of_le tapeThirteen (towerMono (le_of_lt (num_lt.mpr (by decide : 13 < 15))))

theorem peakFive : le (peak (num (B.tapeCode tape) : M)) (num 5) := by
  apply minimize (k := num 2)
  have exactIndex : index (num 2 : M) (num 5) = num 13 := by
    simp only [index,← num_add,← numeral]
  rw [exactIndex]
  exact tapeThirteen

theorem smallPeak : le (peak (num (B.tapeCode tape) : M)) (num 6) :=
  le_trans peakFive (le_of_lt (num_lt.mpr (by decide : 5 < 6)))

theorem source :
    High.Source (num Tag6Accepted.source.code : M) (num 0)
      (num Tag6Padded.tautology.code) := by
  obtain ⟨shape,inputInstance,translation⟩ := Tag6Accepted.sourceData (M := M)
  exact ⟨shape,num Tag6Accepted.source.code,inputInstance,translation⟩

theorem checked :
    Checked (num (B.tapeCode tape) : M) (num Tag6Padded.tautology.code) :=
  High.tapeOk (B.single_correct rfl)

/-- This counterexample concerns Source and Checked only. Its arithmetic
input is true, so it is not a counterexample to the full Time context. -/
theorem acceptedSmall :
    sat (High.args (num Tag6Accepted.source.code : M) (num 0) (num (B.tapeCode tape)))
      I.datum.accepted ∧ lt (peak (num (B.tapeCode tape) : M)) (num 9) :=
  ⟨(High.accepted_iff ..).mpr ⟨_,source,checked⟩,
    lt_of_le_of_lt smallPeak (num_lt.mpr (by decide : 6 < 9))⟩

theorem noSourcePeak :
    ¬ (∀ b a d q : M, High.Source b a q → Checked d q → le (num 9) (peak d)) := by
  intro alleged
  exact not_lt_of_le (alleged _ _ _ _ source checked) acceptedSmall.2

/-- The same actual accepted source also lies below the width-route
threshold.  As before, its true arithmetic input rules out finalAt. -/
theorem acceptedBelowSix :
    sat (High.args (num Tag6Accepted.source.code : M) (num 0) (num (B.tapeCode tape)))
      I.datum.accepted ∧ lt (peak (num (B.tapeCode tape) : M)) (num 6) :=
  ⟨(High.accepted_iff ..).mpr ⟨_,source,checked⟩,
    lt_of_le_of_lt peakFive (num_lt.mpr (by decide : 5 < 6))⟩

theorem noSourcePeakSix :
    ¬ (∀ b a d q : M, High.Source b a q → Checked d q → le (num 6) (peak d)) := by
  intro alleged
  exact not_lt_of_le (alleged _ _ _ _ source checked) acceptedBelowSix.2

#print axioms tapeThirteen
#print axioms peakFive
#print axioms acceptedBelowSix
#print axioms noSourcePeakSix
#print axioms tapeBound
#print axioms acceptedSmall
#print axioms noSourcePeak
end LTF.RULES.MatrixSourcePeak
