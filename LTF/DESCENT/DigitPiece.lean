import LTF.DESCENT.DigitFamily

/-! The probe hook can edit its own slot once before the six steps.
All other auxiliary writes and all later tasks preserve its result. -/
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

open LTF.DESCENT.Trial (fresh kept)

def graphSlot (tag : M) := pair (add (num 15) tag) (num 0)
def couple (x y : M) := doubleSlot (pair x y)
def ordered (x y : M) := couple (couple x x) (couple x y)

def Pin (K : Kit L g p) (w : Site L (finite g p) d) :=
  lt (num 3) w.point.time ∧
    ∀ tag, le tag (num 2) → SlotAt w (graphSlot tag) (P.push w.src (K.name tag))

theorem Pin.bound {K : Kit L g p} (a : Pin K w) :
    le (T.action w.src (S (ceiling L))) (w.point.col (num 0)) :=
  le_trans (T.act_mono K.low) (le_of_lt ((w.earlier a.1).before (zero_le _) (zero_le _)))

theorem Pin.read {K : Kit L g p} (a : Pin K w) (tag : le i (num 2))
    (t : SlotAt w (graphSlot i) y) :
    presentIn p raw (w.point.col (num 0)) x y ↔
    ∃ z, Entry g p i (w.atTime (num 1) (num 0)) z ∧ Full p raw (w.point.col (num 0)) x z := by
  rw [t.unique (a.2 i tag),(K.rep i).fullRead w.row a.bound (w.point.front.bound (zero_le _))]
  constructor
  · rintro ⟨z,⟨_,_,e⟩,f⟩
    exact ⟨z,e,f⟩
  rintro ⟨z,e,f⟩
  have sm := lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self _)))
    (lt_of_le_of_lt a.bound (w.point.front.bound (zero_le _)))
  exact ⟨z,⟨w.row,sm,e⟩,f⟩

structure Piece (K : Kit L g p) (d k v : M) (hd : lt d H) where
  post : M → Test (fieldFrame L (finite g p) d)
  postDef : TOPJOIN.Indexed post k
  postKeep : ∀ {i a x}, lt i a → lt a k → AnySlot a x → Keeps (post i) x
  postFresh : ∀ {i}, lt i k → Keeps (post i) (fresh i)
  postAux : ∀ {i x}, lt i k → AuxSlot i x → x ≠ probeSlot i → Keeps (post i) x
  place : ∀ {i} {w : Site L (finite g p) d}, lt i k → Pin K w →
    (∀ a, lt a i → post a w) →
    kept (tests L (Env.slots (finite g p) d) v hd) i w.point →
    ∃ o, (w = o ∨ Pinned.alter (Env.edit (finite g p) d) (probeSlot i) w o) ∧ post i o

#print axioms Pin.read
end LTF.DESCENT.Digit
