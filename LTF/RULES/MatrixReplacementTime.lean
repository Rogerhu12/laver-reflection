import LTF.TOP3.MatrixEquality
import LTF.TOP3.MatrixTrial

/-! The replacement proof already closes at the syntax width.  The
profile-count weakening is unnecessary for one logical line.  At peak
at least six this width has an interval in the original Blank clock.
The tape, slots, height, count and initial series are unchanged. -/
namespace LTF.RULES.MatrixReplacementTime
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command LTF.TOP3.Command.Age
open LTF.TOP3.Command.Syntax
open LTF.LA2.Checker LTF.I.References
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {n d q : M}

def rateAt (p : M) := width (S (add p p))
noncomputable abbrev rate (d : M) := rateAt (peak d)

private def quad (x : M) := add (add x x) (add x x)

private theorem quadRoom (x : M) :
    le (S (S (S (quad x)))) (pow (num 2) (S (S (S x)))) := by
  have small : le (S x) (pow (num 2) x) := succ_le_of_lt (lt_two_pow_self x)
  have doubled := Wire.plusMono small small
  have four := Wire.plusMono doubled doubled
  have bound : le (S (S (S (S (quad x))))) (pow (num 2) (S (S x))) := by
    simpa only [quad,succ_add,add_succ,two_pow_succ] using four
  exact le_trans (le_of_lt (lt_succ_self _))
    (le_trans bound (pow_le_pow_two (le_of_lt (lt_succ_self _))))

private theorem rateNext (p : M) : rateAt (S p) = quad (rateAt p) := by
  simp only [rateAt,quad,succ_add,add_succ,widthNext]

private def Fits (n : M) :=
  ∀ y, tower (add (num 5) n) = y →
    le (S (S (S (rateAt (add (num 6) n))))) y

private theorem fitsDefined : Definable (Fits (M := M)) := by
  unfold Definable Fits rateAt width S le
  repeat' first
    | apply app₂ (towerDef (M := M))
    | apply dp_all
    | apply dp_imp
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_mul
    | apply dt_pow
    | apply dt_add
    | apply dt_var
    | apply dt_const

private theorem fits (n : M) : Fits n := by
  apply induction_on n fitsDefined
  · intro y value
    have five : tower (num 5 : M) = num 65536 :=
      towerNextNum (a := 4) (b := 16) towerFour
    rw [← value]
    simp only [add_zero,five,rateAt,width,← num_add,← numeral,← num_pow,← num_mul]
    exact le_of_lt (num_lt.mpr (by decide : 24579 < 65536))
  intro j previous y value
  have lower := previous _ rfl
  have next := le_trans (quadRoom (rateAt (add (num 6) j)))
    (pow_le_pow_two lower)
  simpa only [← value,add_succ,rise,rateNext] using next

private theorem offsetRoom (n : M) :
    ∃ t, add t (S (add (num 6) n)) = add (add (num 6) n) (add (num 6) n) ∧
      le (S (S (S (rateAt (add (num 6) n))))) (tower t) := by
  refine ⟨add (num 5) n,?_,fits n _ rfl⟩
  calc
    add (add (num 5) n) (S (add (num 6) n)) =
        add (S (add (num 5) n)) (add (num 6) n) := by rw [add_succ,succ_add]
    _ = add (add (num 6) n) (add (num 6) n) := by rw [← succ_add,← numeral 5]

/-- An internal PA estimate; the excess above six is not required to be
a standard natural number. -/
theorem room {p : M} (large : le (num 6) p) :
    ∃ t, add t (S p) = add p p ∧ le (S (S (S (rateAt p)))) (tower t) := by
  rcases large with strict|rfl
  · obtain ⟨n,rfl⟩ := lt_iff_add.mp strict
    exact offsetRoom (S n)
  simpa only [add_zero] using offsetRoom (num 0 : M)

theorem ready (large : le (num 6) (peak d)) :
    Stack.Ready (limit d) (S (peak d)) (rate d) := by
  obtain ⟨t,indices,bound⟩ := room large
  apply Stack.available bound
  rw [indices]
  exact le_refl _

theorem duration (checked : Checked d q) (large : le (num 6) (peak d)) :
    Stack.Ready (limit d) (S (peak d)) (rate d) ∧ le (rate d) d := by
  have time := ready large
  have below : le (rate d) (limit d) := by
    obtain ⟨x,y,_,start,finish,path⟩ := time
    exact Stack.short start finish path
  exact ⟨time,le_trans below
    (le_trans (le_of_lt (lt_two_pow_self _)) (Syntax.limitLow checked))⟩

variable {s t h H l b : M} {T : Table s t} {L : Series T h H l}
  {P : Slots T h M}

/-- This is an interval for one logical line at its actual width cost,
with the original Blank value and the original series at time zero. -/
def Route (L : Series T h H l) (p : Env.Finite P b) (d : M) :=
  ∃ w z : Matrix.state L p d, (Matrix.walk L p d).Step (rate d) w z ∧
    w.1.time = num 0 ∧ Stack.Blank (limit d) (S (peak d)) w.2.val ∧
    (∀ i, lt i d → Env.At d b w.1.arg i (Names.beta (num 0))) ∧
    ∀ k, le k H → w.1.col k = L.col (num 0) k

theorem route (L : Series T h H l) (p : Env.Finite P b)
    (checked : Checked d q) (large : le (num 6) (peak d)) (length : le d l)
    (old : P.ok (L.col (num 0) (num 0)) (Names.beta (num 0))) :
    Route L p d := by
  obtain ⟨⟨x,y,blank,start,finish,walk⟩,duration⟩ := duration checked large
  obtain ⟨a,valid,initial⟩ := Env.seed p d old
  obtain ⟨w,z,path,atZero,init,cols⟩ :=
    LTF.TOP3.Command.Point.start L (Env.slots p d) valid (le_trans duration length)
  refine ⟨(w,⟨x,start⟩),(z,⟨y,finish⟩),⟨path,walk⟩,atZero,blank,?_,cols⟩
  change ∀ i, lt i d → Env.At d b w.arg i (Names.beta (num 0))
  rw [init]
  exact initial

open Matrix
open Relative (Scale Look spanSize)
open Heredity (Rows)
variable {X K B v c i u x y a : M}
  {raw : M → M → M → Prop} {p : Env.Finite P b}
  {C : Chain T h H l X}
  {E : Rows P raw} {A : Look P raw} {U : M → M → Prop}
  {I : Scale C.series E A (S K)}
  (book : Book I U)
  (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b)
    K (spanSize (S K)) B v d)
  (height : le (add (spanSize (S K)) (S (S (peak d)))) H)
include book lines height

theorem replacementCloses (low : lt (arrow (equal x y) (arrow a u)) d) (wf : WF a) :
    ClosesAt I p d B v (rate d) a := by
  have size := (Syntax.smallerArrow (Syntax.smallerArrow
    (lt_trans low (Syntax.peakBound d))).2).1
  exact layered (C := C) book lines height a u _ size (argR low) wf

theorem replacementPaid (low : lt c d) (rule : Replacement c) :
    RateCost C.series p K (S (peak d)) d B v (rate d) c := by
  refine ⟨low,?_⟩
  obtain ⟨x,y,a,u,rfl,wf,safe,sub⟩ := rule
  intro w t path no
  obtain ⟨equal,n⟩ := (lines.indicated height w low).2.mp no
  obtain ⟨yes,bad⟩ := (lines.indicated height w (argR low)).2.mp n
  have names := namesLow (argL low)
  obtain ⟨z,update,rename,negative⟩ := negativeRename (C := C) lines height
    names.1 names.2 (argL (argR low)) (argR (argR low)) wf safe sub w bad
  exact replacementCloses (C := C) book lines height low wf w z t
    (Joint.ofRename book lines (argL low) equal update rename) path yes negative

/-- Actual raw or fixed-register logical sources; no replacement theorem
is substituted for the checker source. -/
theorem logicalPaid (small : lt i (num 7)) (hit : Wire.Occurs d c (pair i u))
    (checked : Checked (singleton c (pair i u)) c) :
    RateCost C.series p K (S (peak d)) d B v (rate d) c := by
  have low := lt_of_lt_of_le (Wire.checkedLow checked) (belowHost hit)
  refine ⟨low,?_⟩
  intro w t path no
  have rule := logicalCases (C := C) w book lines height small hit checked no
  exact (replacementPaid (C := C) book lines height low rule).2 w t path no

#print axioms room
#print axioms route
#print axioms replacementCloses
#print axioms logicalPaid
end LTF.RULES.MatrixReplacementTime
