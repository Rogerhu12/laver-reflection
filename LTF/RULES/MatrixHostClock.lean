import LTF.RULES.MatrixLocalWidth

/-! The full replay price fits the chronological columns of the original
trial already at the peak supplied by its actual finalAt. This is separate
from the Stack.Blank interval: no age path is inferred from a time bound.
The original Book, Lines, assignment and series are retained. -/
namespace LTF.RULES.MatrixHostClock
open Laver.Arith LTF.A.Model
open LTF.TOP3 LTF.TOP3.Command LTF.TOP3.Command.Age
open LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References
open Relative (Scale Look)
open Heredity (Rows Graded)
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

private theorem offsetTime (n : M) :
    le (total (add (num 6) n)) (Syntax.tower (add (num 8) n)) := by
  let lo := add (add (num 6) n) (add (num 6) n)
  let hi := add (add (num 9) n) (add (num 9) n)
  have height : le (add (num 6) n) (add (num 9) n) :=
    add_le_add_right (le_of_lt (num_lt.mpr (by decide : 6 < 9))) n
  have profiles : le (Syntax.count lo) (Syntax.count hi) :=
    profileMono (Wire.plusMono height height)
  have envelope := Syntax.envelope (m := hi)
    (n := Syntax.count lo) (o := Syntax.count lo) (k := Syntax.count lo)
    n rfl profiles profiles profiles
  have first : le (total (add (num 6) n))
      (add (Syntax.count lo)
        (Syntax.payment (Syntax.count lo) (Syntax.count lo) (Syntax.count hi))) :=
    add_le_add_left
      (Syntax.paymentMono (Syntax.count lo) (Syntax.count lo) profiles)
      (Syntax.count lo)
  exact le_trans first (le_trans
    (le_of_lt (lt_trans (lt_succ_self _) (lt_trans (lt_succ_self _) (lt_succ_self _))))
    envelope)

/-- This only bounds the total number of chronological transitions.
It does not assert Stack.Ready at the old Blank value. -/
theorem withinLimit {d : M} (large : le (num 6) (peak d)) :
    le (fullTime d) (limit d) := by
  obtain ⟨n,value⟩ : ∃ n, peak d = add (num 6) n := by
    rcases large with strict|same
    · obtain ⟨n,value⟩ := lt_iff_add.mp strict
      exact ⟨S n,value⟩
    exact ⟨num 0,by rw [add_zero,same]⟩
  have index : le (add (num 8) n)
      (add (add (num 6) n) (add (num 6) n)) := by
    have shift : add (num 8 : M) n = add (add (num 6) n) (num 2) := by
      rw [num_add 6 2,add_assoc,add_comm (num 2) n,← add_assoc]
    rw [shift]
    exact add_le_add_left
      (le_trans (le_of_lt (num_lt.mpr (by decide : 2 < 6))) (le_add_right ..)) _
  change le (total (peak d)) (Syntax.tower (add (peak d) (peak d)))
  rw [value]
  exact le_trans (offsetTime n) (Syntax.towerMono index)

theorem beforeHost {d q : M} (checked : Checked d q)
    (large : le (num 6) (peak d)) : lt (fullTime d) d :=
  lt_of_le_of_lt (withinLimit large)
    (lt_of_lt_of_le (lt_two_pow_self _) (Syntax.limitLow checked))

theorem originalClock {reading : I.Lines.Reading} {rho : Fin 6 → M}
    (ctx : SatCtx rho (H6.Time.localCtx reading.plan)) :
    lt (fullTime (rho 3)) (rho 2) := by
  obtain ⟨q,_,checked⟩ := MatrixInput.sourceLocal ctx
  exact lt_trans (beforeHost checked (MatrixLocalWidth.peakSix reading.plan rho ctx))
    (OnePoint.Original.hostBelowCount reading.plan rho ctx)

variable {s t h H l b d q : M} {T : Table s t} {P : Slots T h M}

/-- The same original temporal columns and the same zero assignment,
through the whole compressed-replay time. No stack coordinate is asserted. -/
def Clock (L : Series T h H l) (p : Env.Finite P b) (d : M) :=
  ∃ w z : Point L (Env.slots p d),
    (Point.frame L (Env.slots p d)).Step (fullTime d) w z ∧
    w.time = num 0 ∧
    (∀ i, lt i d → Env.At d b w.arg i (Names.beta (num 0))) ∧
    ∀ k, le k H → w.col k = L.col (num 0) k

theorem clock (L : Series T h H l) (p : Env.Finite P b)
    (checked : Checked d q) (large : le (num 6) (peak d))
    (length : le d l)
    (old : P.ok (L.col (num 0) (num 0)) (Names.beta (num 0))) :
    Clock L p d := by
  obtain ⟨a,valid,initial⟩ := Env.seed p d old
  obtain ⟨w,z,path,atZero,atAssignment,columns⟩ :=
    Point.start L (Env.slots p d) valid
      (le_trans (le_of_lt (beforeHost checked large)) length)
  refine ⟨w,z,path,atZero,?_,columns⟩
  rw [atAssignment]
  exact initial

variable {X : M} {raw : M → M → M → Prop}

def Ready (L : Series T h H l) (d : M) :=
  ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s,
      MatrixInput.WrittenLogic L (Heredity.Expiry.finite g p)
        (Heredity.Expiry.restrictedRows g p) (Heredity.Expiry.look g p) d ∧
      Clock L (Heredity.Expiry.finite g p) d

theorem upgrade (C : Chain T h H l X) (checked : Checked d q)
    (positive : lt (num 0) h) (large : le (num 6) (peak d))
    (length : le d l) (ready : MatrixInput.Ready C.series d) :
    Ready C.series d := by
  obtain ⟨b,P,raw,rank,p,g,written⟩ := ready
  have first := C.series.front (num 0) (zero_le _)
  have low := lt_of_lt_of_le positive first.start
  have old := Heredity.Expiry.oldPresent g p
    ⟨first.bound (zero_le _),Names.ordDepth _ low low⟩
  exact ⟨b,P,raw,rank,p,g,written,
    clock C.series (Heredity.Expiry.finite g p) checked large length old⟩

def PreparedAt (rho : Fin 6 → M) :=
  ∃ q, High.Source (rho 5) (rho 4) q ∧ Checked (rho 3) q ∧
    ∃ eta : Fin 33 → M, ∃ ok : sat eta D.Internal.Supply.slots.checked,
      eta 31 = rho 1 ∧ eta 32 = rho 2 ∧
      ∃ c : Synced (actual eta ok) (S (eta 21)) (eta 27) (S (rho 2)) (eta 29) (eta 20),
        Ready c.toChain.series (rho 3)

theorem fromLocal {reading : I.Lines.Reading} {rho : Fin 6 → M}
    (ctx : SatCtx rho (H6.Time.localCtx reading.plan)) : PreparedAt rho := by
  obtain ⟨q,source,tape,eta,ok,trial,count,c,_,length,_,ready⟩ :=
    MatrixInput.fromLocal ctx
  have duration : le (rho 3) (S (rho 2)) :=
    le_trans (le_add_right ..) length
  exact ⟨q,source,tape,eta,ok,trial,count,c,
    upgrade c.toChain tape (zero_lt_succ _)
      (MatrixLocalWidth.peakSix reading.plan rho ctx) duration ready⟩

#print axioms beforeHost
#print axioms originalClock
#print axioms fromLocal
end LTF.RULES.MatrixHostClock
