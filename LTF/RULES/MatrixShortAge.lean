import LTF.TOP3.MatrixTrial

/-! The original profile replay has an interval at the actual peak,
rather than one above it. Only the age carrier changes; the observation
limit, temporal series, assignment and sign book are retained. This
module does not claim that arbitrary unchecked rows fit that carrier. -/
namespace LTF.RULES.MatrixShortAge
open Laver.Arith LTF.A.Model LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References
open Relative (Scale Look spanSize)
open Heredity (Rows)
open Syntax (peak limit)
variable {M : Type} [Ops M] [IsPA M]

private theorem pairMono {a b c d : M} (left : le a c) (right : le b d) :
    le (pair a b) (pair c d) := by
  unfold pair
  exact le_trans (mul_le_mul_right (pow_le_pow_two left) _)
    (mul_le_mul_left (Wire.succMono (mul_le_mul_left right (num 2))) _)

theorem profileMono {a b : M} (order : le a b) :
    le (Syntax.count a) (Syntax.count b) := by
  have next := Wire.succMono order
  have spread : le (Syntax.spread (S a)) (Syntax.spread (S b)) :=
    pow_le_pow_two (Wire.plusMono next next)
  have place : le (Syntax.window a) (Syntax.window b) :=
    pairMono (Wire.succMono next) spread
  have box : le (Syntax.box a) (Syntax.box b) :=
    add_le_add_left place (num 5)
  exact pow_le_pow_two (pairMono box box)

private def total (p : M) :=
  let c := Syntax.count (add p p)
  add c (Syntax.payment c c c)

private theorem offsetRoom (n : M) :
    le (S (S (S (total (add (num 8) n))))) (Syntax.tower (add (num 8) n)) := by
  let lo := add (add (num 8) n) (add (num 8) n)
  let hi := add (add (num 9) n) (add (num 9) n)
  have order : le (add (num 8) n) (add (num 9) n) :=
    add_le_add_right (le_of_lt (num_lt.mpr (by decide : 8 < 9))) n
  have profiles : le (Syntax.count lo) (Syntax.count hi) :=
    profileMono (Wire.plusMono order order)
  have envelope := Syntax.envelope (m := hi)
    (n := Syntax.count lo) (o := Syntax.count lo) (k := Syntax.count lo)
    n rfl profiles profiles profiles
  have payment : le (total (add (num 8) n))
      (add (Syntax.count lo)
        (Syntax.payment (Syntax.count lo) (Syntax.count lo) (Syntax.count hi))) :=
    add_le_add_left
      (Syntax.paymentMono (Syntax.count lo) (Syntax.count lo) profiles) _
  exact le_trans (Wire.succMono (Wire.succMono (Wire.succMono payment))) envelope

/-- This estimate includes the terminal test, the common origin budget
and both inference applications at every actual profile. -/
theorem room {p : M} (large : le (num 8) p) :
    le (S (S (S (total p)))) (Syntax.tower p) := by
  rcases large with strict|rfl
  · obtain ⟨n,rfl⟩ := lt_iff_add.mp strict
    exact offsetRoom (S n)
  simpa only [add_zero] using offsetRoom (num 0 : M)

theorem ready {d : M} (large : le (num 8) (peak d)) :
    Stack.Ready (limit d) (peak d) (fullTime d) := by
  have positive : lt (num 0) (peak d) :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 8)) large
  obtain ⟨i,eq⟩ := pos_is_succ positive
  have bound : le (S (S (S (fullTime d)))) (Syntax.tower (peak d)) := room large
  rw [eq]
  apply Stack.available (t := peak d) (by simpa only [← eq] using bound)
  rw [← eq]
  exact le_refl _

theorem duration {d q : M} (checked : Checked d q)
    (large : le (num 8) (peak d)) :
    Stack.Ready (limit d) (peak d) (fullTime d) ∧ le (fullTime d) d := by
  have interval := ready large
  have bound : le (fullTime d) (limit d) := by
    obtain ⟨x,y,_,start,finish,path⟩ := interval
    exact Stack.short start finish path
  exact ⟨interval,le_trans bound
    (le_trans (le_of_lt (lt_two_pow_self _)) (Syntax.limitLow checked))⟩

variable {s t h H l b d q : M} {T : Table s t} {P : Slots T h M}

noncomputable abbrev State (L : Series T h H l) (p : Env.Finite P b) (d : M) :=
  Joint L (Env.slots p d) (Stack.frame (limit d) (peak d))

noncomputable abbrev Walk (L : Series T h H l) (p : Env.Finite P b) (d : M) :=
  frame L (Env.slots p d) (Stack.frame (limit d) (peak d))

def Route (L : Series T h H l) (p : Env.Finite P b) (d : M) :=
  ∃ w z : State L p d, (Walk L p d).Step (fullTime d) w z ∧
    w.1.time = num 0 ∧ Stack.Blank (limit d) (peak d) w.2.val ∧
    (∀ i, lt i d → Env.At d b w.1.arg i (Names.beta (num 0))) ∧
    ∀ k, le k H → w.1.col k = L.col (num 0) k

theorem route (L : Series T h H l) (p : Env.Finite P b)
    (checked : Checked d q) (large : le (num 8) (peak d)) (length : le d l)
    (old : P.ok (L.col (num 0) (num 0)) (Names.beta (num 0))) :
    Route L p d := by
  obtain ⟨⟨x,y,blank,start,finish,walk⟩,duration⟩ := duration checked large
  obtain ⟨a,valid,initial⟩ := Env.seed p d old
  obtain ⟨w,z,path,atZero,init,cols⟩ :=
    Point.start L (Env.slots p d) valid (le_trans duration length)
  refine ⟨(w,⟨x,start⟩),(z,⟨y,finish⟩),⟨path,walk⟩,atZero,blank,?_,cols⟩
  change ∀ i, lt i d → Env.At d b w.1.arg i (Names.beta (num 0))
  rw [init]
  exact initial

variable {raw : M → M → M → Prop} {E : Rows P raw} {A : Look P raw}

/-- The very same existential book and full sign table are retained.
The shortened carrier is a separate field, not an unchecked-row law. -/
theorem withBook (L : Series T h H l) (p : Env.Finite P b)
    (checked : Checked d q) (large : le (num 8) (peak d)) (length : le d l)
    (old : P.ok (L.col (num 0) (num 0)) (Names.beta (num 0)))
    (written : LTF.TOP3.Command.Age.Matrix.Written L p E A d) :
    ∃ J : Scale L E A (S (limit d)), ∃ U : M → M → Prop, ∃ B v : M,
      Book J U ∧
      Lines L (Env.edit p d) (atomAt L raw U d b) (limit d) (ceiling d) B v d ∧
      Route L p d := by
  obtain ⟨J,U,B,v,book,lines⟩ := written
  exact ⟨J,U,B,v,book,lines,route L p checked large length old⟩

#print axioms ready
#print axioms withBook
end LTF.RULES.MatrixShortAge
