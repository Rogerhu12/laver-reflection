import LTF.DESCENT.DigitForwardTrace
import LTF.DESCENT.ValuePaid
import LTF.DESCENT.ValueRead

/-! A scored assignment realizes the three arithmetic graphs at every
named pair of numbers for which the final membership bit was paid. -/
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

open Trial (Scored address R memAddress)
open LTF.TOPJOIN (addressLeft slotEq)
variable {tag : M}

theorem hasResult (t : le tag (num 2)) (x y : M) : ∃ z, Act tag x y z := by
  rcases tagCases t with rfl|rfl|rfl
  · exact ⟨_,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,.inr (.inl ⟨rfl,rfl⟩)⟩
  exact ⟨_,.inr (.inr ⟨rfl,rfl⟩)⟩

private theorem outputSlot {K : Kit L g p}
    (pin : Pin K w) (pos : lt (num 0) h) (high : le (num 12) H)
    (pairs : ∀ i, lt i k → Doubled i w) (fits : ∀ i, lt i k → Early pos i w)
    (t : le tag (num 2)) (act : Act tag x y z) (hx : At w i x) (hy : At w j y)
    (hz : At w r z) (low : lt (ordered (ordered i j) r) k) :
    ∃ a b, SlotAt w (ordered (ordered i j) r) a ∧ SlotAt w (graphSlot tag) b ∧
      presentIn p raw (w.point.col (num 0)) a b := by
  have ij := lt_trans (orderedLeft _ _) low
  have li := lt_trans (orderedLeft _ _) ij
  have lj := lt_trans (orderedRight _ _) ij
  have lr := lt_trans (orderedRight _ _) low
  obtain ⟨u,a,_⟩ := hx.2
  obtain ⟨v,b,_⟩ := hy.2
  obtain ⟨c,d,_⟩ := hz.2
  obtain ⟨m,p,q⟩ := readOrderedSmall pairs ij a b
  obtain ⟨n,s,f⟩ := readOrderedSmall pairs low p d
  have g := pin.2 tag t
  exact ⟨n,_,s,g,graphMember pos high pin t g act hx hy hz (fits _ li) (fits _ lj) (fits _ lr)
    q f a b d⟩

variable {hd : lt d H} {start endPt : Assign c g p d}
  {a : Site c.series (finite g p) d} {K : Kit c.series g p} {hr : lt (S (num 0)) H}

theorem forward (sc : Scored c g p v hd k n u start a.point endPt)
    (pin : Pin K a) (init : Initial a) (high : le (num 12) H)
    (paid : ∀ i, lt i k → stamp c.series g p d pos hr i a) : Forward k (bit u) := by
  have pairs (i : M) (l : lt i k) : Doubled i a := (paid i l).2.1
  have fits (i : M) (l : lt i k) : Early pos i a := (paid i l).2.2
  refine ⟨twoUnder sc pairs,?_⟩
  rintro tag i j _ _ _ t rfl rfl rfl l m q x y
  obtain ⟨i',hx⟩ := (readBlock sc init l).mp x
  obtain ⟨j',hy⟩ := (readBlock sc init m).mp y
  obtain ⟨z,act⟩ := hasResult t i' j'
  have low := lt_trans addressLeft q
  have opLow : lt (op tag i j) k :=
    lt_trans (snd_lt_pair (num 11) _) (lt_trans (orderedRight _ _) low)
  have hz := paidOp (paid _ opLow).1 hx hy act
  obtain ⟨b,c,r,g,mem⟩ := outputSlot pin pos high pairs fits t act hx hy hz low
  rw [memAddress sc q,slotEq r,slotEq g]
  exact mem

#print axioms forward
end LTF.DESCENT.Digit
