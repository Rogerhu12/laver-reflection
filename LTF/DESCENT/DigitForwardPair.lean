import LTF.DESCENT.DigitMember
import LTF.TOPJOIN.Transfer
import LTF.TOPJOIN.ReadMarks

/-! Ordered pairs at small addresses only depend on smaller doubleton
tasks. Observing all lower atomic names then reads each doubleton. -/
namespace LTF.DESCENT.Digit
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.RULES.LongTrial.Number
open LTF.TOPJOIN (Site fieldFrame SlotAt Keeps AuxSlot AnySlot AuxStart Written
  Input inputAt inputPoint inputDef motion afterStep putSlot putLater readSlot)
variable {M : Type} [Ops M] [IsPA M] {s t h H b i j k u v x y z n m r l d e f X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {L : Series T h H l}
  {w o last : Site L (finite g p) d} {pos : lt (num 0) h}
  {B : Test (fieldFrame L (finite g p) d)}

open Trial (Scored address label labelAt eqAddress memAddress freshAbove)
open LTF.TOPJOIN (TwoAt addressLeft addressRight)

theorem coupleHigh (i j : M) : lt (pair i j) (couple i j) := snd_lt_pair ..

theorem coupleLeft (i j : M) : lt i (couple i j) :=
  lt_trans (fst_lt_pair ..) (coupleHigh i j)

theorem coupleRight (i j : M) : lt j (couple i j) :=
  lt_trans (snd_lt_pair ..) (coupleHigh i j)

theorem orderedLeft (i j : M) : lt i (ordered i j) :=
  lt_trans (coupleLeft i j) (coupleRight (couple i i) _)

theorem orderedRight (i j : M) : lt j (ordered i j) :=
  lt_trans (coupleRight i j) (coupleRight (couple i i) _)

theorem readOrderedSmall (paid : ∀ i, lt i k → Doubled i w) (low : lt (ordered i j) k)
    (hi : SlotAt w i x) (hj : SlotAt w j y) :
    ∃ z, SlotAt w (ordered i j) z ∧ Graph.Ordered g p (w.point.col (num 0)) x y z := by
  have l := lt_trans (coupleLeft (couple i i) (couple i j)) low
  have r := lt_trans (coupleRight (couple i i) (couple i j)) low
  exact readOrdered (paid _ (lt_trans (coupleHigh i i) l))
    (paid _ (lt_trans (coupleHigh i j) r))
    (paid _ (lt_trans (coupleHigh _ _) low)) hi hj

variable {hd : lt d H} {start endPt : Assign c g p d}
  {a : Site c.series (finite g p) d}

theorem slotUnder (sc : Scored c g p v hd k n u start a.point endPt)
    (low : lt i k) : SlotAt a i (label a.point i) :=
  labelAt a.point (lt_of_lt_of_le (lt_trans low (freshAbove _)) sc.room)

theorem twoUnder (sc : Scored c g p v hd k n u start a.point endPt)
    (paid : ∀ i, lt i k → Doubled i a) (i j : M) :
    TwoAt k (bit u) i j (couple i j) := by
  intro z l m r
  have t := lt_trans addressRight l
  have q := paid _ (lt_trans (coupleHigh i j) t)
  obtain ⟨x,h,p⟩ := q.read (slotUnder sc (lt_trans addressRight m))
    (slotUnder sc (lt_trans addressRight r))
  have eq := (slotUnder sc t).unique h
  rw [memAddress sc l,eqAddress sc m,eqAddress sc r,eq]
  exact p.read a.point.front.base (le_refl _) (a.point.front.bound (zero_le _)) _

#print axioms readOrderedSmall
#print axioms twoUnder
end LTF.DESCENT.Digit
