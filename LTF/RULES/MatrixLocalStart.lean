import LTF.TOP3.MatrixPicked
import LTF.TOP3.MatrixEquality

/-! A genuine original Blank state exists already from Checked.
This constructs the initial state, not the long profile-count Route.
-/
namespace LTF.RULES.MatrixLocalStart
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command LTF.TOP3.Command.Age
open LTF.TOP3.Command.Age.Stack LTF.TOP3.Command.Syntax
open LTF.B.HeadCheck LTF.I.References
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {d q K i x : M}

private theorem pairMono {a b c e : M} (left : le a c) (right : le b e) :
    le (pair a b) (pair c e) := by
  unfold pair
  exact le_trans (mul_le_mul_right (pow_le_pow_two left) _)
    (mul_le_mul_left (Wire.succMono (mul_le_mul_left right (num 2))) _)

private theorem oneLower (tag : Nat) (x : M) : le (num 2) (one tag x) := by
  have positive : le (num 1) (pair x (num 0)) := by
    rw [numeral 0]
    exact succ_le_of_lt (pair_pos ..)
  have step := succ_le_of_lt
    (lt_of_le_of_lt positive (snd_lt_pair (num tag) (pair x (num 0))))
  simpa only [← numeral 1] using step

private theorem threeLower (tag : Nat) (x y z : M) :
    le (num 2) (three tag x y z) := by
  have positive : le (num 1) (pair x (pair y (pair z (num 0)))) := by
    rw [numeral 0]
    exact succ_le_of_lt (pair_pos ..)
  have step := succ_le_of_lt
    (lt_of_le_of_lt positive (snd_lt_pair (num tag) _))
  simpa only [← numeral 1] using step

private theorem rowLower {q rule tail : M} (source : le (num 2) rule) :
    le (num 524288) (row q rule tail) := by
  have ruleBound := pairMono source (le_refl (num 0))
  have outputBound := pairMono (zero_le q) ruleBound
  have lineBound := pairMono (le_refl (num 0)) outputBound
  have tapeBound := pairMono lineBound (zero_le tail)
  have exactMinimum : (row (num 0) (num 2) (num 0) : M) = num 524288 := by
    simp only [row,pair,S,← num_pow,← num_mul,← num_add]
  change le (row (num 0) (num 2) (num 0)) (row q rule tail) at tapeBound
  rwa [exactMinimum] at tapeBound

theorem checkedLower (ok : Checked d q) : le (num 524288) d := by
  have head : Head d := checkedHead (ext d (ext q Fin.elim0)) (.var 0) (.var 1) ok
  cases head with
  | logic out tail tag args small => exact rowLower (oneLower 0 (pair tag args))
  | zf out tail tag => exact rowLower (oneLower 0 (one 7 tag))
  | scheme out tail parameter => exact rowLower (oneLower 0 (one 8 parameter))
  | mp out tail first second body => exact rowLower (threeLower 1 first second body)
  | gen out tail first name body => exact rowLower (threeLower 2 first name body)

theorem checkedPeak (ok : Checked d q) : le (num 2) (peak d) := by
  apply le_of_not_lt
  intro small
  rw [numeral 1] at small
  have bound := lt_succ.mp small
  have index : le (S (S (S (add (peak d) (peak d))))) (num 5) := by
    simpa only [← num_add,← numeral] using
      Wire.succMono (Wire.succMono (Wire.succMono (Wire.plusMono bound bound)))
  have low := lt_of_lt_of_le (peakBound d) (towerMono index)
  have five : tower (num 5 : M) = num 65536 :=
    towerNextNum (a := 4) (b := 16) towerFour
  rw [five] at low
  exact not_lt_of_le
    (le_trans (le_of_lt (num_lt.mpr (by decide : 65536 < 524288))) (checkedLower ok)) low


/-- Existence of a genuine blank address uses internal induction on the
depth, including nonstandard depths; no interval is postulated. -/
theorem blankLive (K i : M) (low : le (num 3) K) :
    ∃ x, Blank K (S i) x ∧ Live K (S i) x := by
  let P := fun j : M => ∃ x, Blank K (S j) x ∧ Live K (S j) x
  have defined : Definable P := by
    unfold Definable P S
    apply dp_ex
    exact dp_and
      (app₂ (blankDef K) (dt_add (dt_var 1) (dt_const (num 1))) (dt_var 0))
      (app₂ (liveDef K) (dt_add (dt_var 1) (dt_const (num 1))) (dt_var 0))
  apply induction_on i defined
  · refine ⟨pair K (num 3),blankFirst K,?_⟩
    rw [← numeral 0]
    exact oneLive.mpr ⟨le_refl _,low⟩
  rintro j ⟨x,blank,live⟩
  exact ⟨pair x (num 0),blankNext blank,
    livePair.mpr ⟨live,x,live,(laws K (S j)).1 x live⟩⟩

theorem limitLow (ok : Checked d q) : le (num 16) (limit d) := by
  have index : le (num 4) (add (peak d) (peak d)) := by
    simpa only [← num_add] using Wire.plusMono (checkedPeak ok) (checkedPeak ok)
  have bound := towerMono index
  rw [towerFour] at bound
  exact bound

variable {s t h H l b : M} {T : Table s t} {L : Series T h H l}
  {P : Slots T h M}

/-- All coordinates are the original coordinates of the given series.
The auxiliary clock is the original Blank instance at limit(d). -/
def Initial (L : Series T h H l) (p : Env.Finite P b) (d : M) :=
  ∃ w : Matrix.state L p d,
    w.1.time = num 0 ∧ Blank (limit d) (S (peak d)) w.2.val ∧
    (∀ i, lt i d → Env.At d b w.1.arg i (Names.beta (num 0))) ∧
    ∀ k, le k H → w.1.col k = L.col (num 0) k

theorem initial (L : Series T h H l) (p : Env.Finite P b)
    (ok : Checked d q)
    (old : P.ok (L.col (num 0) (num 0)) (Names.beta (num 0))) :
    Initial L p d := by
  have low : le (num 3) (limit d) :=
    le_trans (le_of_lt (num_lt.mpr (by decide : 3 < 16))) (limitLow ok)
  obtain ⟨x,blank,live⟩ := blankLive (limit d) (peak d) low
  obtain ⟨a,g,k⟩ := Env.seed p d old
  obtain ⟨w,z,path,atZero,init,cols⟩ :=
    LTF.TOP3.Command.Point.start L (Env.slots p d) g (zero_le l)
  refine ⟨(w,⟨x,live⟩),atZero,blank,?_,cols⟩
  change ∀ i, lt i d → Env.At d b w.arg i (Names.beta (num 0))
  rw [init]
  exact k

#print axioms checkedLower
#print axioms checkedPeak
#print axioms blankLive
#print axioms initial
end LTF.RULES.MatrixLocalStart
