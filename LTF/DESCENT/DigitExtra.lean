import LTF.DESCENT.DigitStart
import LTF.DESCENT.DigitCongr

/-! The reverse probes, the numerical decisions and doubletons share a
single six-step budget and one assignment. -/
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

open LTF.DESCENT.Trial (fresh freshAbove kept)
open LTF.TOPJOIN (Recorded Indexed Extra)
variable {K : Kit L g p} {hd : lt d H}

theorem tall (width : le (pair (num 20) k) d) (hd : lt d H) : le (num 12) H :=
  le_of_lt (lt_trans (num_lt.mpr (by decide : 12 < 20))
    (lt_trans (fst_lt_pair ..) (lt_of_le_of_lt width hd)))

theorem height (a : le (num 12) H) : lt (S (num 0)) H := by
  rw [← numeral 0]
  exact lt_of_lt_of_le (num_lt.mpr (by decide)) a

private theorem jointRecorded {A B : Test (fieldFrame L (finite g p) d)}
    (a : Recorded A) (b : Recorded B) : Recorded (A.both B) := by
  obtain ⟨R,rd,r⟩ := a
  obtain ⟨S,sd,x⟩ := b
  exact ⟨fun j => R j ∧ S j,dp_and rd sd,fun w => and_congr (r w) (x w)⟩

private theorem jointIndexed {A B : M → Test (fieldFrame L (finite g p) d)}
    (a : Indexed A k) (b : Indexed B k) : Indexed (fun i => (A i).both (B i)) k := by
  obtain ⟨R,rd,r⟩ := a
  obtain ⟨S,sd,x⟩ := b
  exact ⟨fun i j => R i j ∧ S i j,dp_and rd sd,fun i l w => and_congr (r i l w) (x i l w)⟩

private theorem advancePaid (Q : Piece K d k v hd) (hr : lt (S (num 0)) H)
    (width : le (pair (num 20) k) d) (low : lt i k)
    (free : ∀ x, AuxSlot i x → Keeps B x) (path : Pinned.Step (add (num 6) n) w o)
    (ok : B w) (time : lt (num 0) w.point.time)
    (old : ∀ j, lt j i → Paid (requests M) pos j w) (probe : Q.post i w) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ stamp L g p d pos hr i y ∧ Q.post i y := by
  have clear (x : M) (a : AuxSlot i x) (ne : x ≠ probeSlot i) :
      Keeps (B.both (Q.post i)) x :=
    fun e t => ⟨free x a e t.1,Q.postAux low a ne e t.2⟩
  obtain ⟨y,z,s,⟨b,q⟩,t⟩ := placeStamp hr width low clear path ⟨ok,probe⟩ time old
  exact ⟨y,z,s,b,t,q⟩

private theorem advancePiece (Q : Piece K d k v hd) (pos : lt (num 0) h)
    (hr : lt (S (num 0)) H) (width : le (pair (num 20) k) d) (low : lt i k)
    (free : ∀ x, AuxSlot i x → Keeps B x) (path : Pinned.Step (add (num 6) n) w o)
    (ok : B w) (pin : Pin K w)
    (old : ∀ j, lt j i → stamp L g p d pos hr j w ∧ Q.post j w)
    (signs : kept (tests L (Env.slots (finite g p) d) v hd) i w.point) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ stamp L g p d pos hr i y ∧ Q.post i y := by
  have time := lt_trans (num_lt.mpr (by decide : 0 < 3)) pin.1
  obtain ⟨u,act,q⟩ := Q.place low pin (fun j l => (old j l).2) signs
  rcases act with rfl|e
  · exact advancePaid Q hr width low free path ok time (fun j l => (old j l).1.1) q
  have aux : AuxSlot i (probeSlot i) := .inr (.inr (.inr rfl))
  obtain ⟨z,t⟩ := putLater e path
  refine advancePaid Q hr width low free t (free _ aux e ok) (by rw [← e.2.1]; exact time) ?_ q
  intro j l
  exact postKeep (requests M) L g p d pos hr (lt_trans l (auxWide aux))
    (fun _ a => auxEarlier a (.inr (.inl aux)) l) e (old j l).1.1

noncomputable def extra (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (base : lt (num 1) h) (positive : lt (num 0) k)
    (width : le (pair (num 20) k) d) (hd : lt d H) {K : Kit c.series g p}
    (Q : Piece K d k v hd) : Extra c.series (finite g p) d k v hd where
  init := (LTF.RULES.LongTrial.Number.init c.series g p d base).both (pins K d)
  post i := (stamp c.series g p d (lt_trans zero_lt_one base) (height (tall width hd)) i).both
    (Q.post i)
  initDef := jointRecorded (initDef c g p d base) (pinsDef K d)
  postDef := jointIndexed (stampDef c g p d k (lt_trans zero_lt_one base)
    (height (tall width hd))) Q.postDef
  initKeep := by
    intro i x _ a w o e t
    exact ⟨initKeep c.series g p d base a e t.1,Pin.keep t.2 e a⟩
  postKeep := by
    intro i j x l m a w o e t
    exact ⟨stampKeep c.series g p d (lt_trans zero_lt_one base) (height (tall width hd))
      (lt_of_lt_of_le l (anyHigh a)) (fun _ b => auxEarlier b a l) e t.1,
      Q.postKeep l m a e t.2⟩
  postFresh := by
    intro i l w o e t
    exact ⟨stampKeep c.series g p d (lt_trans zero_lt_one base) (height (tall width hd))
      (freshAbove _) (fun _ b => auxFresh b) e t.1,Q.postFresh l e t.2⟩
  beginAt free path time ok := start K base positive width free path time ok
  advance low free path ok pin old signs :=
    advancePiece Q (lt_trans zero_lt_one base) (height (tall width hd)) width low
      free path ok pin.2 old signs

#print axioms extra
end LTF.DESCENT.Digit
