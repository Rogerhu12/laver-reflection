import LTF.GROWTH.Witness.Seal
import LTF.DESCENT.SampleBuild
import LTF.DESCENT.DigitMember

/-! The cut at the scored point and at its marked image. The first
coordinate in the original column is still below the table level. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table Digit ColumnM)
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.TOPJOIN
open LTF.TOP3.Command.Names (Ok beta)
open LTF.RULES.LongTrial.Number (betaAnchor)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
  {w o last : Site L (finite g p) d} {B : Test (fieldFrame L (finite g p) d)}
  {R : Ramp L x} {pos : lt (num 0) h} {A : Apparatus L g p D f}
open LTF.DESCENT.Trial (Scored address R)
open LTF.RULES.LongTrial.Number (Paid At Alias MapAt)
variable {hi : lt d H} {J : Root A x}
  {w₀ w₁ w₂ : Site c.series (finite g p) d}
  {row : Apparatus c.series g p D f} {root : Root row x}

noncomputable def capAt (o : Site L (finite g p) d) := o.atTime (num 0) (num 0)

theorem capBounds (seed : Initial J o) :
    lt x (capAt o) ∧ lt (capAt o) s ∧ lt (capAt o) (o.atTime (num 3) (num 0)) := by
  have step := lt_of_lt_of_le A.above seed.1.1
  have lo := le_trans (le_of_lt step) o.point.bound
  have gap := (L.edge _ _ (num_lt.mpr (by decide : 0 < 3)) lo).map (o.earlier step).src.top
  have bound := (L.front (num 0) (zero_le _)).bound (zero_le _)
  exact ⟨lt_of_lt_of_le J.short.input (T.act_ge (le_of_lt bound) o.src),
    scopeLive o (zero_le _),gap.before (zero_le _) (zero_le _)⟩

theorem capHere (seed : Initial J o) :
    Band g p (capAt o) (o.atTime (num 3) (num 0)) (P.push o.src J.cap) :=
  J.bound.move o.row (scopeLive o (le_trans (le_of_lt A.above) seed.1.1))

theorem capNext (seed : Initial J o) :
    Band g p (o.atTime (num 3) (num 0)) (o.atTime (num 6) (num 0))
      (P.push (o.advance f) (P.push o.src J.cap)) := by
  have low : le (num 6) o.point.time :=
    le_trans (le_add_left ..) (le_trans (stageLe _ (by decide : 6 ≤ 20)) seed.1.1)
  have high := le_trans low o.point.bound
  have first := timeShift (i := num 0) o A.drive (by rw [zero_add]; exact A.rootLimit)
  have next := timeShift (i := num 3) o A.drive (by rw [← num_add]; exact high)
  rw [zero_add] at first
  rw [← num_add] at next
  have old := capHere seed
  unfold capAt at old
  have moved := old.move (Pinned.rowAt A.drive o) (by rw [next]; exact scopeLive o low)
  rw [first,next] at moved
  exact moved

theorem bandRead (sc : Scored c g p v hi k n u w₀.point w₁.point w₂.point)
    (lo : lt (address 1 i j) k) (tag : SlotAt w₁ j y)
    (range : Band g p a z y) (lim : le z (w₁.point.col (num 0))) :
    DESCENT.Trial.R (bit u) i j ↔ ∃ m, At w₁ i m ∧ lt m a := by
  have r := w₁.point.front.bound (zero_le _)
  have low := lt_of_lt_of_le (lt_trans (lt_trans addressLeft lo)
    (DESCENT.Trial.freshAbove _)) sc.room
  obtain ⟨val,t⟩ := readSlot w₁ low
  rw [memRead sc lo t tag,range.read w₁.point.front.base lim r]
  constructor
  · rintro ⟨m,b,q⟩
    exact ⟨m,⟨⟨r,Names.betaDepth (lt_of_lt_of_le b (le_trans range.2.1 lim))⟩,
      val,t,q⟩,b⟩
  rintro ⟨m,q,b⟩
  exact ⟨m,b,DESCENT.Digit.slotBeta q t⟩

theorem valueImage (drive : Drive L (num 3) f) (step : Pinned.Step (num 3) o last)
    (hr : lt (S (num 0)) H) (m : Mates f i o)
    (paid : Paid (RULES.LongTrial.Number.requests M) pos (shift i) o)
    (z : At o i n) : At o (shift i) n := by
  refine (MapAt.step hr pos (shift i) step).reverse hr (le_refl _)
    (paid.1 _ (le_refl _)) ?_
  obtain ⟨ok,y,atY,t⟩ := z
  have row := Pinned.rowAt drive o
  have live := Pinned.roomAt drive step _ (zero_le _)
  have hit := Full.act g t row live
  rw [betaAnchor g pos n o.point.front.start ok row live,
    Pinned.stepAt drive step _ (zero_le _)] at hit
  have hi := afterStep step
  exact ⟨⟨last.point.front.bound (zero_le _),ok.2.mono hi hi⟩,
    _,(m.read atY).later step,hit⟩

#print axioms bandRead
#print axioms valueImage
end LTF.GROWTH.Witness
